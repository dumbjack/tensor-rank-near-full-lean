module

public import Mathlib

/-!
# Maximal CP Rank of Near-Full Complex 3-Tensors

Proves `Arxiv.«0805.3777».isMaxRank_of_le_min`: for $3 \le m \le n$ and $u \le \min(4, m)$,
the maximal CP rank of a complex $m \times n \times (mn - u)$ tensor is $mn - \lceil u / 2 \rceil$
(Atkinson–Stephens 1979; Bruzda–Friedland–Życzkowski 2024, (4.24)).
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/-! ## Part 1: Tensor Rank and Slice-Space Bridge -/

section SliceBridge

open Matrix

/-- Construct a `HolorIndex [m, n, p]` from three coordinates. -/
def mkIdx3 {m n p : ℕ} (i : Fin m) (j : Fin n) (k : Fin p) : HolorIndex [m, n, p] :=
  ⟨[i.1, j.1, k.1], by simp⟩

/-- Construct a `HolorIndex [m]` from a single coordinate. -/
def mkIdx1 {m : ℕ} (i : Fin m) : HolorIndex [m] :=
  ⟨[i.1], by simp⟩

/-- The `k`-th `m × n` slice of a `Holor ℂ [m, n, p]`. -/
def sliceOfHolor {m n p : ℕ} (T : Holor ℂ [m, n, p]) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℂ :=
  fun i j => T (mkIdx3 i j k)

/-- Build a `Holor ℂ [m, n, p]` from `p` matrix slices. -/
def holorOfSlices {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℂ) :
    Holor ℂ [m, n, p] :=
  fun idx =>
    match idx with
    | ⟨[i, j, k], h⟩ =>
      have hi : i < m := (List.forall₂_cons.mp h).1
      have hj : j < n := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
      have hk : k < p := (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).2).1
      S ⟨k, hk⟩ ⟨i, hi⟩ ⟨j, hj⟩

@[simp]
lemma sliceOfHolor_holorOfSlices {m n p : ℕ} (S : Fin p → Matrix (Fin m) (Fin n) ℂ) (k : Fin p) :
    sliceOfHolor (holorOfSlices S) k = S k := by
  ext i j
  rfl

lemma holorOfSlices_sliceOfHolor {m n p : ℕ} (T : Holor ℂ [m, n, p]) :
    holorOfSlices (sliceOfHolor T) = T := by
  funext ⟨l, hl⟩
  match l, hl with
  | [i, j, k], h => rfl

/-- The subspace of `m × n` matrices spanned by the `p` slices of `T`. -/
def sliceSpan {m n p : ℕ} (T : Holor ℂ [m, n, p]) : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ) :=
  Submodule.span ℂ (Set.range (sliceOfHolor T))

/-- A subspace `W` of `m × n` matrices has tensor rank at most `r` if it is contained in the
span of `r` rank-1 (or rank-≤ 1) matrices `u t ⬝ (v t)ᵀ`. -/
def HasRankLe {m n : ℕ} (W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ),
    W ≤ Submodule.span ℂ (Set.range fun t => Matrix.vecMulVec (u t) (v t))

lemma HasRankLe.mono {m n : ℕ} {W₁ W₂ : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    (hW : W₁ ≤ W₂) (h : HasRankLe W₂ r) : HasRankLe W₁ r := by
  rcases h with ⟨u, v, huv⟩
  exact ⟨u, v, hW.trans huv⟩

lemma HasRankLe.le_of_le {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r₁ r₂ : ℕ}
    (h : HasRankLe W r₁) (hr : r₁ ≤ r₂) : HasRankLe W r₂ := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨fun t => if ht : t.1 < r₁ then u ⟨t.1, ht⟩ else 0,
          fun t => if ht : t.1 < r₁ then v ⟨t.1, ht⟩ else 0, ?_⟩
  refine huv.trans (Submodule.span_mono ?_)
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨t.1, lt_of_lt_of_le t.2 hr⟩, ?_⟩
  simp [t.2]

lemma HasRankLe.sup {m n : ℕ} {W₁ W₂ : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r₁ r₂ : ℕ}
    (h₁ : HasRankLe W₁ r₁) (h₂ : HasRankLe W₂ r₂) : HasRankLe (W₁ ⊔ W₂) (r₁ + r₂) := by
  rcases h₁ with ⟨u₁, v₁, huv₁⟩
  rcases h₂ with ⟨u₂, v₂, huv₂⟩
  refine ⟨Fin.append u₁ u₂, Fin.append v₁ v₂, sup_le ?_ ?_⟩
  · refine huv₁.trans (Submodule.span_mono ?_)
    rintro _ ⟨t, rfl⟩
    refine ⟨Fin.castAdd r₂ t, ?_⟩
    simp [Fin.append_left]
  · refine huv₂.trans (Submodule.span_mono ?_)
    rintro _ ⟨t, rfl⟩
    refine ⟨Fin.natAdd r₁ t, ?_⟩
    simp [Fin.append_right]


lemma finrank_span_range_le {E : Type*} [AddCommGroup E] [Module ℂ E] {r : ℕ} (f : Fin r → E) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range f)) ≤ r := by
  classical
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range f))
      ≤ (Set.range f).toFinset.card := finrank_span_le_card _
    _ ≤ (Finset.univ : Finset (Fin r)).card := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = r := Finset.card_fin r

lemma HasRankLe.finrank_le {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    (h : HasRankLe W r) : Module.finrank ℂ W ≤ r := by
  rcases h with ⟨u, v, huv⟩
  exact (Submodule.finrank_mono huv).trans (finrank_span_range_le _)

/-- Every `Holor.CPRankMax1` tensor in `[m, n, p]` is `a ⊗ b ⊗ c` for three vectors. -/
lemma cprankMax1_eq_outer {m n p : ℕ} {T : Holor ℂ [m, n, p]} (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin m → ℂ) (b : Fin n → ℂ) (c : Fin p → ℂ),
      ∀ k : Fin p, sliceOfHolor T k = c k • Matrix.vecMulVec a b := by
  cases h with
  | cons x y hx =>
    cases hx with
    | cons y₁ y₂ hy =>
      cases hy with
      | cons z₁ z₂ hz =>
        cases hz with
        | nil =>
          refine ⟨fun i => x (mkIdx1 i), fun j => y₁ (mkIdx1 j),
                  fun k => z₁ (mkIdx1 k) * z₂ ⟨[], List.Forall₂.nil⟩, ?_⟩
          intro k
          ext i j
          change x ⟨[i.1], _⟩ * (y₁ ⟨[j.1], _⟩ * (z₁ ⟨[k.1], _⟩ * z₂ ⟨[], _⟩)) =
            (z₁ ⟨[k.1], _⟩ * z₂ ⟨[], _⟩) * (x ⟨[i.1], _⟩ * y₁ ⟨[j.1], _⟩)
          ring

/-- Any outer product `a ⊗ b ⊗ c` satisfies `Holor.CPRankMax1`. -/
lemma cprankMax1_outer {m n p : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) (c : Fin p → ℂ) :
    Holor.CPRankMax1 (holorOfSlices (fun k => c k • Matrix.vecMulVec a b)) := by
  let x : Holor ℂ [m] := fun idx => match idx with | ⟨[i], h⟩ => a ⟨i, (List.forall₂_cons.mp h).1⟩
  let y : Holor ℂ [n] := fun idx => match idx with | ⟨[j], h⟩ => b ⟨j, (List.forall₂_cons.mp h).1⟩
  let z : Holor ℂ [p] := fun idx => match idx with | ⟨[k], h⟩ => c ⟨k, (List.forall₂_cons.mp h).1⟩
  let one0 : Holor ℂ [] := fun _ => 1
  have h1 : Holor.CPRankMax1 (Holor.mul x (Holor.mul y (Holor.mul z one0))) :=
    Holor.CPRankMax1.cons x _ (Holor.CPRankMax1.cons y _
      (Holor.CPRankMax1.cons z one0 (Holor.CPRankMax1.nil one0)))
  have heq : holorOfSlices (fun k => c k • Matrix.vecMulVec a b) =
      Holor.mul x (Holor.mul y (Holor.mul z one0)) := by
    funext ⟨l, hl⟩
    match l, hl with
    | [i, j, k], h =>
      change c ⟨k, _⟩ * (a ⟨i, _⟩ * b ⟨j, _⟩) = a ⟨i, _⟩ * (b ⟨j, _⟩ * (c ⟨k, _⟩ * 1))
      ring
  rwa [heq]

lemma cprankMax_imp_hasRankLe {m n p : ℕ} :
    ∀ {r : ℕ} {T : Holor ℂ [m, n, p]}, Holor.CPRankMax r T → HasRankLe (sliceSpan T) r
  | 0, T, h => by
    cases h with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      rw [sliceSpan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have h0 : sliceOfHolor (0 : Holor ℂ [m, n, p]) k = 0 := by ext i j; rfl
      rw [h0]
      exact Submodule.zero_mem _
  | r + 1, T, h => by
    cases h with
    | succ _ T₁ T₂ h₁ h₂ =>
      obtain ⟨a, b, c, hc⟩ := cprankMax1_eq_outer h₁
      obtain ⟨u, v, huv⟩ := cprankMax_imp_hasRankLe h₂
      refine ⟨Fin.cons a u, Fin.cons b v, ?_⟩
      rw [sliceSpan, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hadd : sliceOfHolor (T₁ + T₂) k = sliceOfHolor T₁ k + sliceOfHolor T₂ k := by
        ext i j; rfl
      rw [hadd, hc k]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨0, by simp⟩
      · have hmem : sliceOfHolor T₂ k ∈ sliceSpan T₂ :=
          Submodule.subset_span ⟨k, rfl⟩
        exact (Submodule.span_mono (by
          rintro _ ⟨t, rfl⟩
          exact ⟨t.succ, by simp⟩)) (huv hmem)

lemma hasRankLe_imp_cprankMax {m n p : ℕ} {T : Holor ℂ [m, n, p]} {r : ℕ}
    (h : HasRankLe (sliceSpan T) r) : Holor.CPRankMax r T := by
  rcases h with ⟨u, v, huv⟩
  have hslice : ∀ k : Fin p, ∃ c : Fin r → ℂ,
      sliceOfHolor T k = ∑ t : Fin r, c t • Matrix.vecMulVec (u t) (v t) := by
    intro k
    have hmem : sliceOfHolor T k ∈
        Submodule.span ℂ (Set.range fun t => Matrix.vecMulVec (u t) (v t)) :=
      huv (Submodule.subset_span ⟨k, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using hslice
  have hT : T = ∑ t : Fin r,
      holorOfSlices (fun k => c k t • Matrix.vecMulVec (u t) (v t)) := by
    rw [← holorOfSlices_sliceOfHolor T]
    funext ⟨l, hl⟩
    match l, hl with
    | [i, j, k], h =>
      have hi : i < m := (List.forall₂_cons.mp h).1
      have hj : j < n := (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).1
      have hk_lt : k < p := (List.forall₂_cons.mp (List.forall₂_cons.mp (List.forall₂_cons.mp h).2).2).1
      have hk : sliceOfHolor T ⟨k, hk_lt⟩ =
          ∑ t : Fin r, c ⟨k, hk_lt⟩ t • Matrix.vecMulVec (u t) (v t) := hc ⟨k, hk_lt⟩
      have hval := congr_fun (congr_fun hk ⟨i, hi⟩) ⟨j, hj⟩
      have hsum : (∑ t : Fin r, holorOfSlices (fun k => c k t • Matrix.vecMulVec (u t) (v t))) ⟨[i, j, k], h⟩ =
          ∑ t : Fin r, (holorOfSlices (fun k => c k t • Matrix.vecMulVec (u t) (v t))) ⟨[i, j, k], h⟩ :=
        Finset.sum_apply _ _ _
      rw [hsum]
      simpa [holorOfSlices, sliceOfHolor, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hval
  rw [hT]
  clear hT hc huv T
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Holor.CPRankMax.zero
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    exact Holor.CPRankMax.succ r _ _ (cprankMax1_outer (u 0) (v 0) (fun k => c k 0))
      (ih (fun t => u t.succ) (fun t => v t.succ) (fun k t => c k t.succ))

/-- Main bridge: `T.cprank ≤ r` iff `HasRankLe (sliceSpan T) r`. -/
lemma cprank_le_iff_hasRankLe {m n p : ℕ} (T : Holor ℂ [m, n, p]) (r : ℕ) :
    T.cprank ≤ r ↔ HasRankLe (sliceSpan T) r := by
  classical
  constructor
  · intro h
    have hspec : Holor.CPRankMax T.cprank T := by
      unfold Holor.cprank
      exact Nat.find_spec (p := fun k => Holor.CPRankMax k T)
        (H := ⟨[m, n, p].prod, Holor.cprankMax_upper_bound T⟩)
    exact (cprankMax_imp_hasRankLe hspec).le_of_le h
  · intro h
    unfold Holor.cprank
    exact Nat.find_min' (p := fun k => Holor.CPRankMax k T)
      (H := ⟨[m, n, p].prod, Holor.cprankMax_upper_bound T⟩) (hasRankLe_imp_cprankMax h)

/-- Linear equivalence on `Matrix (Fin m) (Fin n) ℂ` given by `X ↦ P * X * Q`. -/
def mulLeftRightLin {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun X := P * X * Q
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

lemma mulLeftRight_vecMulVec {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    P * Matrix.vecMulVec a b * Q = Matrix.vecMulVec (P.mulVec a) (Qᵀ.mulVec b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ k, (∑ l, P i l * (a l * b k)) * Q k j
      = ∑ k, ∑ l, P i l * a l * (Q k j * b k) := by
        congr 1; ext k; rw [Finset.sum_mul]; congr 1; ext l; ring
    _ = ∑ l, ∑ k, (P i l * a l) * (Q k j * b k) := Finset.sum_comm
    _ = (∑ l, P i l * a l) * (∑ k, Q k j * b k) := by
        rw [Finset.sum_mul_sum]

lemma HasRankLe.map_mulLeftRight {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (h : HasRankLe W r) : HasRankLe (W.map (mulLeftRightLin P Q)) r := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨fun t => P.mulVec (u t), fun t => Qᵀ.mulVec (v t), ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hmem := huv hX
  rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem ⊢
  rcases hmem with ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  simp only [map_sum, map_smul, mulLeftRightLin, LinearMap.coe_mk, AddHom.coe_mk,
    mulLeftRight_vecMulVec]

lemma HasRankLe.of_mulLeftRight {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : HasRankLe (W.map (mulLeftRightLin P Q)) r) : HasRankLe W r := by
  have h1 := h.map_mulLeftRight P⁻¹ Q⁻¹
  refine h1.mono ?_
  intro X hX
  refine ⟨P * X * Q, ⟨X, hX, rfl⟩, ?_⟩
  simp only [mulLeftRightLin, LinearMap.coe_mk, AddHom.coe_mk]
  calc P⁻¹ * (P * X * Q) * Q⁻¹
      = (P⁻¹ * P) * X * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
    _ = X := by rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
        Matrix.one_mul, Matrix.mul_one]

/-- Transpose linear map on `Matrix (Fin m) (Fin n) ℂ`. -/
def transposeLin {m n : ℕ} : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin m) ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

lemma HasRankLe.transpose {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    (h : HasRankLe W r) : HasRankLe (W.map transposeLin) r := by
  rcases h with ⟨u, v, huv⟩
  refine ⟨v, u, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hmem := huv hX
  rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem ⊢
  rcases hmem with ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  simp only [map_sum, map_smul, transposeLin, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

lemma HasRankLe.of_transpose {m n : ℕ} {W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)} {r : ℕ}
    (h : HasRankLe (W.map transposeLin) r) : HasRankLe W r := by
  have h1 := h.transpose
  refine h1.mono ?_
  intro X hX
  exact ⟨Xᵀ, ⟨X, hX, rfl⟩, Matrix.transpose_transpose X⟩

/-- Any subspace `W` of `finrank ≤ p` is realized as `sliceSpan T` for some `T : Holor ℂ [m, n, p]`. -/
lemma exists_holor_with_sliceSpan {m n p : ℕ}
    (W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (hdim : Module.finrank ℂ W ≤ p) :
    ∃ T : Holor ℂ [m, n, p], sliceSpan T = W := by
  classical
  let b := Module.finBasis ℂ W
  let S : Fin p → Matrix (Fin m) (Fin n) ℂ := fun k =>
    if hk : k.1 < Module.finrank ℂ W then (b ⟨k.1, hk⟩).1 else 0
  refine ⟨holorOfSlices S, ?_⟩
  apply le_antisymm
  · rw [sliceSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [sliceOfHolor_holorOfSlices]
    dsimp [S]
    split_ifs with hk
    · exact (b ⟨k.1, hk⟩).2
    · exact W.zero_mem
  · intro X hX
    have hrep := b.sum_repr ⟨X, hX⟩
    have hXeq : X = ∑ i : Fin (Module.finrank ℂ W), (b.repr ⟨X, hX⟩ i) • (b i).1 := by
      have hval : (⟨X, hX⟩ : W).1 = (∑ i : Fin (Module.finrank ℂ W), (b.repr ⟨X, hX⟩ i) • b i).1 :=
        congr_arg Subtype.val hrep.symm
      rw [Submodule.coe_sum] at hval
      exact hval
    rw [hXeq]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hdim⟩, ?_⟩
    rw [sliceOfHolor_holorOfSlices]
    dsimp [S]
    simp [i.2]

/-- Matrix unit `E i j` as a rank-1 matrix `vecMulVec (Pi.single i 1) (Pi.single j 1)`. -/
lemma single_eq_vecMulVec {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix.single i j (1 : ℂ) = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.vecMulVec_apply, ha, hb, eq_comm]

lemma hasRankLe_top {m n : ℕ} : HasRankLe (⊤ : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (m * n) := by
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨fun t => Pi.single (e t).1 1, fun t => Pi.single (e t).2 1, ?_⟩
  intro X _
  have hX : X = ∑ p : Fin m × Fin n, X p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [Matrix.single]
    · intro p _ hne
      have : ¬(p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp [Matrix.single, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hX]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  rw [single_eq_vecMulVec]
  apply Submodule.subset_span
  exact ⟨e.symm p, by simp⟩

end SliceBridge

/-! ## Part 2: Lower Bounds (u = 0, 1, 2, 3, 4) -/

section LowerBounds

open Matrix

/-- Trace bilinear pairing `tr(Aᵀ X) = ∑ i j, A i j * X i j`. -/
def tracePairing {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun X := ∑ i : Fin m, ∑ j : Fin n, A i j * X i j
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; ext i; congr 1; ext j; ring

lemma finrank_matrix_eq {m n : ℕ} :
    Module.finrank ℂ (Matrix (Fin m) (Fin n) ℂ) = m * n := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Bshouty's Block-Embedding Lower Bound:
If `W₀ ⊆ M_{r×s}` cannot be covered by `< R₀` rank-1 matrices, then `ι(W₀) ⊕ M_out ⊆ M_{m×n}`
has dimension `mn - rs + dim W₀` and cannot be covered by `< (mn - rs) + R₀` rank-1 matrices. -/
lemma bshouty_block_lower_bound {m n r s R₀ : ℕ} (hr : r ≤ m) (hs : s ≤ n)
    (W₀ : Submodule ℂ (Matrix (Fin r) (Fin s) ℂ))
    (hR₀ : ∀ d < R₀, ¬ HasRankLe W₀ d) :
    let π : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ :=
      { toFun := fun X i j => X (Fin.castLE hr i) (Fin.castLE hs j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let W := W₀.comap π
    Module.finrank ℂ W = m * n - r * s + Module.finrank ℂ W₀ ∧
    ∀ d < m * n - r * s + R₀, ¬ HasRankLe W d := by
  intro π W
  have hπ_surj : Function.Surjective π := by
    intro Y
    refine ⟨fun i j => if hi : i.1 < r then if hj : j.1 < s then Y ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0, ?_⟩
    ext i j
    change (if hi : i.1 < r then if hj : j.1 < s then Y ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) = Y i j
    simp [i.2, j.2]
  have hker_dim : Module.finrank ℂ (LinearMap.ker π) = m * n - r * s := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, finrank_matrix_eq, finrank_matrix_eq] at h
    omega
  have hW_dim : Module.finrank ℂ W = m * n - r * s + Module.finrank ℂ W₀ := by
    let πW : W →ₗ[ℂ] W₀ :=
      { toFun := fun X => ⟨π X.1, X.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπW_surj : Function.Surjective πW := by
      rintro ⟨Y, hY⟩
      obtain ⟨X, rfl⟩ := hπ_surj Y
      exact ⟨⟨X, hY⟩, rfl⟩
    have hkerW : Module.finrank ℂ (LinearMap.ker πW) = Module.finrank ℂ (LinearMap.ker π) := by
      let e : LinearMap.ker πW ≃ₗ[ℂ] LinearMap.ker π :=
        { toFun := fun x => ⟨x.1.1, by
            have hx : πW x.1 = 0 := x.2
            exact congr_arg Subtype.val hx⟩
          invFun := fun x => ⟨⟨x.1, by
            change π x.1 ∈ W₀
            rw [LinearMap.mem_ker.mp x.2]; exact W₀.zero_mem⟩, by
            change (⟨π x.1, _⟩ : W₀) = 0
            exact Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have h := LinearMap.finrank_range_add_finrank_ker πW
    rw [LinearMap.range_eq_top.mpr hπW_surj, finrank_top, hkerW, hker_dim] at h
    omega
  refine ⟨hW_dim, ?_⟩
  intro d hd ⟨u, v, huv⟩
  let V := Submodule.span ℂ (Set.range fun t => Matrix.vecMulVec (u t) (v t))
  have hV_dim : Module.finrank ℂ V ≤ d := finrank_span_range_le _
  have hker_le_V : LinearMap.ker π ≤ V := by
    intro X hX
    apply huv
    change π X ∈ W₀
    rw [LinearMap.mem_ker.mp hX]
    exact W₀.zero_mem
  let V₀ := V.map π
  have hW₀_le_V₀ : W₀ ≤ V₀ := by
    intro Y hY
    obtain ⟨X, rfl⟩ := hπ_surj Y
    exact ⟨X, huv hY, rfl⟩
  have hV₀_dim : Module.finrank ℂ V₀ < R₀ := by
    let πV : V →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ := π.comp V.subtype
    have hrange : LinearMap.range πV = V₀ := by
      ext Y; simp [πV, V₀]
    have hkerV : Module.finrank ℂ (LinearMap.ker πV) = m * n - r * s := by
      let e : LinearMap.ker πV ≃ₗ[ℂ] LinearMap.ker π :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hker_le_V x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, hker_dim]
    have h := LinearMap.finrank_range_add_finrank_ker πV
    rw [hrange, hkerV] at h
    omega
  -- V₀ is spanned by rank-≤1 matrices π(u t ⬝ v tᵀ), so it has a basis of finrank V₀ of them
  have hV₀_span : V₀ = Submodule.span ℂ (Set.range fun t =>
      Matrix.vecMulVec (fun i => u t (Fin.castLE hr i)) (fun j => v t (Fin.castLE hs j))) := by
    have : V₀ = Submodule.span ℂ (π '' Set.range fun t => Matrix.vecMulVec (u t) (v t)) :=
      Submodule.map_span π _
    rw [this, ← Set.range_comp]
    rfl
  -- Extract a spanning subset of size finrank V₀
  have hV₀_rank : HasRankLe V₀ (Module.finrank ℂ V₀) := by
    classical
    let g : Fin d → Matrix (Fin r) (Fin s) ℂ := fun t =>
      Matrix.vecMulVec (fun i => u t (Fin.castLE hr i)) (fun j => v t (Fin.castLE hs j))
    have hspan_top : Submodule.span ℂ (Set.range fun t => (⟨g t, by
        rw [hV₀_span]; exact Submodule.subset_span ⟨t, rfl⟩⟩ : V₀)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨Y, hY⟩ _
      rw [hV₀_span, Submodule.mem_span_range_iff_exists_fun ℂ] at hY
      rcases hY with ⟨c, rfl⟩
      have hsum : (⟨∑ t, c t • g t, hY⟩ : V₀) =
          ∑ t, c t • (⟨g t, by rw [hV₀_span]; exact Submodule.subset_span ⟨t, rfl⟩⟩ : V₀) := by
        ext; simp
      rw [hsum]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℂ
      (Set.range fun t : Fin d => (⟨g t, by rw [hV₀_span]; exact Submodule.subset_span ⟨t, rfl⟩⟩ : V₀))
    have hs_top : Submodule.span ℂ s = ⊤ := by
      rw [hs_span]; exact hspan_top
    have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
    let _ := hs_fin.fintype
    let b := Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_top])
    have hcard : Fintype.card s = Module.finrank ℂ V₀ := by
      rw [← Module.finrank_eq_card_basis b]
    let e : Fin (Module.finrank ℂ V₀) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    have hex : ∀ k : Fin (Module.finrank ℂ V₀), ∃ t : Fin d, (e k).1.1 = g t := by
      intro k
      obtain ⟨t, ht⟩ := hs_sub (e k).2
      exact ⟨t, by simpa using congr_arg Subtype.val ht.symm⟩
    choose idx hidx using hex
    refine ⟨fun k i => u (idx k) (Fin.castLE hr i), fun k j => v (idx k) (Fin.castLE hs j), ?_⟩
    intro Y hY
    have hrep := b.sum_repr ⟨Y, hY⟩
    have hYeq : Y = ∑ x : s, (b.repr ⟨Y, hY⟩ x) • x.1.1 := by
      have hval := congr_arg Subtype.val hrep.symm
      simpa [b, Submodule.coe_sum] using hval
    rw [hYeq]
    apply Submodule.sum_mem
    intro x _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨e.symm x, ?_⟩
    change g (idx (e.symm x)) = x.1.1
    rw [← hidx (e.symm x)]
    simp
  exact hR₀ (Module.finrank ℂ V₀) hV₀_dim (hV₀_rank.mono hW₀_le_V₀)

/-- Core 2×2 obstruction: `W₂ = {X ∈ M₂×₂ : X 0 0 = 0, X 0 1 + X 1 0 = 0}` has `finrank = 2`
and rank `≥ 3`. -/
lemma obstruction_2x2 :
    ∃ W₀ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ),
      Module.finrank ℂ W₀ = 2 ∧ ∀ d < 3, ¬ HasRankLe W₀ d := by
  let W₀ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := {X | X 0 0 = 0 ∧ X 0 1 + X 1 0 = 0}
      add_mem' := fun {X Y} hX hY => ⟨by simp [hX.1, hY.1], by
        simp only [Matrix.add_apply]; linear_combination hX.2 + hY.2⟩
      zero_mem' := ⟨rfl, by simp⟩
      smul_mem' := fun c {X} hX => ⟨by simp [hX.1], by
        simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hX.2⟩ }
  -- Basis of W₀: E₀₁ - E₁₀ and E₁₁
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  have hM₁ : M₁ ∈ W₀ := ⟨by norm_num [M₁], by norm_num [M₁]⟩
  have hM₂ : M₂ ∈ W₀ := ⟨by norm_num [M₂], by norm_num [M₂]⟩
  have hdim : Module.finrank ℂ W₀ = 2 := by
    let e : (Fin 2 → ℂ) ≃ₗ[ℂ] W₀ :=
      { toFun := fun f => ⟨f 0 • M₁ + f 1 • M₂, W₀.add_mem (W₀.smul_mem _ hM₁) (W₀.smul_mem _ hM₂)⟩
        invFun := fun X => ![X.1 0 1, X.1 1 1]
        left_inv := fun f => by ext i; fin_cases i <;> simp [M₁, M₂]
        right_inv := fun ⟨X, hX⟩ => by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [M₁, M₂]
          · exact hX.1.symm
          · linear_combination -hX.2
        map_add' := fun f g => by ext i j; simp [add_smul]; ring
        map_smul' := fun c f => by ext i j; simp [smul_add, mul_smul] }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  refine ⟨W₀, hdim, ?_⟩
  intro d hd hrank
  have hle : 2 ≤ d := by
    have := hrank.finrank_le; omega
  have hd2 : d = 2 := by omega
  subst hd2
  rcases hrank with ⟨u, v, huv⟩
  let V := Submodule.span ℂ (Set.range fun t : Fin 2 => Matrix.vecMulVec (u t) (v t))
  have hV_dim : Module.finrank ℂ V ≤ 2 := finrank_span_range_le _
  have hV_eq : W₀ = V := Submodule.eq_of_le_of_finrank_le huv (by omega)
  -- Every generator vecMulVec (u t) (v t) lies in W₀, so its (0, 1) entry is 0!
  have hgen0 : ∀ t : Fin 2, (Matrix.vecMulVec (u t) (v t)) 0 1 = 0 := by
    intro t
    have hmem : Matrix.vecMulVec (u t) (v t) ∈ W₀ := by
      rw [hV_eq]; exact Submodule.subset_span ⟨t, rfl⟩
    have h00 : u t 0 * v t 0 = 0 := hmem.1
    have h01 : u t 0 * v t 1 + u t 1 * v t 0 = 0 := hmem.2
    rcases mul_eq_zero.mp h00 with hu0 | hv0
    · simp [Matrix.vecMulVec_apply, hu0]
    · simp only [Matrix.vecMulVec_apply]
      rw [hv0, mul_zero, add_zero] at h01
      exact h01
  have hM₁_mem : M₁ ∈ V := huv hM₁
  rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hM₁_mem
  rcases hM₁_mem with ⟨c, hc⟩
  have h01 := congr_fun (congr_fun hc 0) 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hgen0, mul_zero,
    Finset.sum_const_zero] at h01
  norm_num [M₁] at h01

/-- Core 4×2 obstruction: `W₄ = {X ∈ M₄×₂ : X 1 1 = 0, X 3 1 = 0, X 0 1 = X 1 0, X 2 1 = X 3 0}`
has `finrank = 4` and rank `≥ 6` (the pencil `(I₄, E₀₁ + E₂₃)`). -/
lemma obstruction_4x2 :
    ∃ W₀ : Submodule ℂ (Matrix (Fin 4) (Fin 2) ℂ),
      Module.finrank ℂ W₀ = 4 ∧ ∀ d < 6, ¬ HasRankLe W₀ d := by
  let W₀ : Submodule ℂ (Matrix (Fin 4) (Fin 2) ℂ) :=
    { carrier := {X | X 1 1 = 0 ∧ X 3 1 = 0 ∧ X 0 1 = X 1 0 ∧ X 2 1 = X 3 0}
      add_mem' := fun {X Y} hX hY =>
        ⟨by simp [hX.1, hY.1], by simp [hX.2.1, hY.2.1],
         by simp [hX.2.2.1, hY.2.2.1], by simp [hX.2.2.2, hY.2.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      smul_mem' := fun c {X} hX =>
        ⟨by simp [hX.1], by simp [hX.2.1],
         by simp [hX.2.2.1], by simp [hX.2.2.2]⟩ }
  -- 4 slices: columns of (I₄, N) where N = E₀₁ + E₂₃
  let A : Fin 4 → Matrix (Fin 4) (Fin 2) ℂ := fun k =>
    match k with
    | 0 => !![1, 0; 0, 0; 0, 0; 0, 0]
    | 1 => !![0, 1; 1, 0; 0, 0; 0, 0]
    | 2 => !![0, 0; 0, 0; 1, 0; 0, 0]
    | 3 => !![0, 0; 0, 0; 0, 1; 1, 0]
  have hA : ∀ k : Fin 4, A k ∈ W₀ := by
    intro k; fin_cases k <;> exact ⟨by simp [A], by simp [A], by simp [A], by simp [A]⟩
  have hdim : Module.finrank ℂ W₀ = 4 := by
    let e : (Fin 4 → ℂ) ≃ₗ[ℂ] W₀ :=
      { toFun := fun f => ⟨∑ k : Fin 4, f k • A k,
          W₀.sum_mem fun k _ => W₀.smul_mem _ (hA k)⟩
        invFun := fun X k => X.1 k 0
        left_inv := fun f => by
          ext k; fin_cases k <;> simp [Fin.sum_univ_four, A]
        right_inv := fun ⟨X, hX⟩ => by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, A]
          · exact hX.2.2.1.symm
          · exact hX.1.symm
          · exact hX.2.2.2.symm
          · exact hX.2.1.symm
        map_add' := fun f g => by ext i j; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by ext i j; simp [Finset.smul_sum, mul_smul] }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  refine ⟨W₀, hdim, ?_⟩
  intro d hd hrank
  have hle : HasRankLe W₀ 5 := hrank.le_of_le (by omega)
  rcases hle with ⟨u, v, huv⟩
  -- Express each A k as ∑ t : Fin 5, c k t • u t ⬝ (v t)ᵀ
  have hA_rep : ∀ k : Fin 4, ∃ c : Fin 5 → ℂ,
      A k = ∑ t : Fin 5, c t • Matrix.vecMulVec (u t) (v t) := by
    intro k
    have hmem := huv (hA k)
    rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using hA_rep
  -- Define 4×4 matrices: I₄ = ∑ t, (v t 0) • u t ⬝ (c · t)ᵀ and N = ∑ t, (v t 1) • u t ⬝ (c · t)ᵀ
  let N : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  have hI_eq : (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      ∑ t : Fin 5, (v t 0) • Matrix.vecMulVec (u t) (fun k => c k t) := by
    ext i k
    have hval := congr_fun (congr_fun (hc k) i) 0
    have hleft : A k i 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) i k := by
      fin_cases i <;> fin_cases k <;> simp [A]
    rw [← hleft, hval]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1; ext t; ring
  have hN_eq : N = ∑ t : Fin 5, (v t 1) • Matrix.vecMulVec (u t) (fun k => c k t) := by
    ext i k
    have hval := congr_fun (congr_fun (hc k) i) 1
    have hleft : A k i 1 = N i k := by
      fin_cases i <;> fin_cases k <;> simp [A, N]
    rw [← hleft, hval]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    congr 1; ext t; ring
  -- Since I₄ has full rank 4, the vectors {(v t 0) • u t : t ∈ Fin 5} span ℂ⁴!
  -- Hence 4 of them are linearly independent; pick the remaining index t₀ : Fin 5.
  have hspan_top : Submodule.span ℂ (Set.range fun t : Fin 5 => v t 0 • u t) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (1 : Matrix (Fin 4) (Fin 4) ℂ).mulVec x := by simp
    rw [hx, hI_eq]
    have hmul : (∑ t : Fin 5, (v t 0) • Matrix.vecMulVec (u t) (fun k => c k t)).mulVec x =
        ∑ t : Fin 5, (∑ k : Fin 4, c k t * x k) • (v t 0 • u t) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro k _; ring
    rw [hmul]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  -- Pick a 4-element subset of Fin 5 whose (v t 0 • u t) are linearly independent
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℂ
    (Set.range fun t : Fin 5 => v t 0 • u t)
  have hs_top : Submodule.span ℂ s = ⊤ := by rw [hs_span]; exact hspan_top
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ := hs_fin.fintype
  let b := Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_top])
  have hcard_s : Fintype.card s = 4 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let es : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  have hex_idx : ∀ r : Fin 4, ∃ t : Fin 5, v t 0 • u t = (es r).1 := by
    intro r
    obtain ⟨t, ht⟩ := hs_sub (es r).2
    exact ⟨t, ht⟩
  choose idx hidx using hex_idx
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ h
    apply es.injective
    apply Subtype.ext
    rw [← hidx r₁, ← hidx r₂, h]
  -- Every idx r has v (idx r) 0 ≠ 0 (since b (es r) ≠ 0)
  have hv0_ne : ∀ r : Fin 4, v (idx r) 0 ≠ 0 := by
    intro r hv0
    have h0 : (es r).1 = 0 := by rw [← hidx r, hv0, zero_smul]
    exact b.ne_zero (es r) (by simpa [b] using h0)
  -- There is a unique index t₅ : Fin 5 not in range idx
  have hex_t5 : ∃ t₅ : Fin 5, ∀ r : Fin 4, idx r ≠ t₅ := by
    by_contra h
    push Not at h
    have hsurj : Function.Surjective idx := h
    have := Fintype.card_le_of_surjective idx hsurj
    simp at this
  obtain ⟨t₅, ht₅⟩ := hex_t5
  -- Decompose Fin 5 into range idx and {t₅}
  have huniv5 : (Finset.univ : Finset (Fin 5)) = insert t₅ (Finset.univ.image idx) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases ht : t = t₅
    · exact Or.inl ht
    · right
      -- since Finset.univ.image idx has card 4 and doesn't contain t₅, it's univ \ {t₅}
      have hcard_img : (Finset.univ.image idx).card = 4 := by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
      have hnotmem : t₅ ∉ Finset.univ.image idx := by
        simp [ht₅]
      have hsub : Finset.univ.image idx ⊆ Finset.univ.erase t₅ := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl; exact hnotmem hx
      have heq_set : Finset.univ.image idx = Finset.univ.erase t₅ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
      have : t ∈ Finset.univ.image idx := by rw [heq_set]; exact Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩
      simpa using this
  -- Build invertible P whose r-th column is v (idx r) 0 • u (idx r)
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i r => (v (idx r) 0 • u (idx r)) i
  have hP_cols : LinearIndependent ℂ (fun r : Fin 4 => fun i : Fin 4 => P i r) := by
    have : (fun r : Fin 4 => fun i : Fin 4 => P i r) = fun r => b (es r) := by
      funext r i
      simp only [P, Matrix.of_apply, b, Module.Basis.mk_apply]
      exact congr_fun (hidx r) i
    rw [this]
    exact b.linearIndependent.comp es es.injective
  have hP_unit : IsUnit P.det := by
    have hdet : P.det ≠ 0 := by
      intro h0
      have hnt := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rcases hnt with ⟨w, hw0, hw⟩
      have hcomb : ∑ r : Fin 4, w r • (fun i => P i r) = 0 := by
        ext i
        have hi := congr_fun hw i
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      have := Fintype.linearIndependent_iff.mp hP_cols w hcomb
      exact hw0 (funext this)
    exact isUnit_iff_ne_zero.mpr hdet
  -- Define diagonal D = diag(v (idx r) 1 / v (idx r) 0), M = P * D * P⁻¹
  let lam : Fin 4 → ℂ := fun r => v (idx r) 1 / v (idx r) 0
  let M : Matrix (Fin 4) (Fin 4) ℂ := P * Matrix.diagonal lam * P⁻¹
  -- Key identity: M * (v (idx r) 0 • u (idx r)) = v (idx r) 1 • u (idx r)
  have hM_col : ∀ r : Fin 4, M.mulVec (v (idx r) 0 • u (idx r)) = v (idx r) 1 • u (idx r) := by
    intro r
    have hPe : P.mulVec (Pi.single r 1) = v (idx r) 0 • u (idx r) := by
      ext i; simp [Matrix.mulVec, dotProduct, P, Pi.single_apply]
    rw [← hPe]
    change (P * Matrix.diagonal lam * P⁻¹).mulVec (P.mulVec (Pi.single r 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hP_unit, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hdiag : (Matrix.diagonal lam).mulVec (Pi.single r (1 : ℂ)) = lam r • Pi.single r 1 := by
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = r <;> simp [hj]
    rw [hdiag, Matrix.mulVec_smul, hPe, smul_smul, div_mul_cancel₀ _ (hv0_ne r)]
  -- Therefore N - M has rank ≤ 1! Explicitly, (N - M) = vecMulVec w (fun k => c k t₅)
  let w : Fin 4 → ℂ := v t₅ 1 • u t₅ - M.mulVec (v t₅ 0 • u t₅)
  have hNM : N - M = Matrix.vecMulVec w (fun k => c k t₅) := by
    have hM_I : M = M * (1 : Matrix (Fin 4) (Fin 4) ℂ) := (Matrix.mul_one M).symm
    have hM_sum : M = ∑ t : Fin 5, Matrix.vecMulVec (M.mulVec (v t 0 • u t)) (fun k => c k t) := by
      nth_rw 1 [hM_I]
      rw [hI_eq, Matrix.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      ext i k
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _; ring
    have hN_sum : N = ∑ t : Fin 5, Matrix.vecMulVec (v t 1 • u t) (fun k => c k t) := by
      rw [hN_eq]; apply Finset.sum_congr rfl; intro t _; ext i k
      simp [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
    rw [hN_sum, hM_sum, ← Finset.sum_sub_distrib, huniv5,
      Finset.sum_insert (by simp [ht₅]), Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    have hzero : ∑ r : Fin 4, (Matrix.vecMulVec (v (idx r) 1 • u (idx r)) (fun k => c k (idx r)) -
        Matrix.vecMulVec (M.mulVec (v (idx r) 0 • u (idx r))) (fun k => c k (idx r))) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [hM_col r, sub_self]
    rw [hzero, add_zero]
    ext i k
    simp [w, Matrix.vecMulVec_apply, sub_mul, mul_assoc]
  -- Now the 6-line kernel argument!
  -- Let K = ker (c · t₅) = {x : Fin 4 → ℂ | ∑ k, c k t₅ * x k = 0}. Then finrank K ≥ 3.
  let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑ k : Fin 4, c k t₅ * x k
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
  let K := LinearMap.ker φ
  have hK_dim : 3 ≤ Module.finrank ℂ K := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
        _ = 1 := Module.finrank_self ℂ
    rw [Module.finrank_fin_fun] at h
    change 3 ≤ Module.finrank ℂ (LinearMap.ker φ)
    omega
  -- On K, M.mulVec x = N.mulVec x
  have hM_eq_N : ∀ x ∈ K, M.mulVec x = N.mulVec x := by
    intro x hx
    have hsub : (N - M).mulVec x = 0 := by
      rw [hNM]
      ext i
      have hφ : ∑ k : Fin 4, c k t₅ * x k = 0 := hx
      calc (Matrix.vecMulVec w (fun k => c k t₅)).mulVec x i
          = w i * ∑ k : Fin 4, c k t₅ * x k := by
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
            congr 1; ext k; ring
        _ = 0 := by rw [hφ, mul_zero]
    rw [Matrix.sub_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  -- M is diagonalizable, so M.mulVec (M.mulVec x) = 0 → M.mulVec x = 0
  have hM_ker2 : ∀ x : Fin 4 → ℂ, M.mulVec (M.mulVec x) = 0 → M.mulVec x = 0 := by
    intro x hx
    have hM2 : M * M = P * Matrix.diagonal (fun r => lam r * lam r) * P⁻¹ := by
      simp only [M]
      calc P * diagonal lam * P⁻¹ * (P * diagonal lam * P⁻¹)
          = P * diagonal lam * (P⁻¹ * P) * diagonal lam * P⁻¹ := by simp [Matrix.mul_assoc]
        _ = P * (diagonal lam * diagonal lam) * P⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hP_unit, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = P * diagonal (fun r => lam r * lam r) * P⁻¹ := by rw [Matrix.diagonal_mul_diagonal]
    rw [Matrix.mulVec_mulVec, hM2] at hx
    let y := P⁻¹.mulVec x
    have hy : ∀ r : Fin 4, lam r * lam r * y r = 0 := by
      have hPy : P.mulVec (fun r => lam r * lam r * y r) = 0 := by
        have hdiag2 : (Matrix.diagonal fun r => lam r * lam r).mulVec y =
            fun r => lam r * lam r * y r := funext (Matrix.mulVec_diagonal _ _)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hx
        change P.mulVec ((Matrix.diagonal fun r => lam r * lam r).mulVec y) = 0 at hx
        rwa [hdiag2] at hx
      have h0 : (fun r => lam r * lam r * y r) = 0 := by
        have := congr_arg P⁻¹.mulVec hPy
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      intro r; exact congr_fun h0 r
    have hy1 : ∀ r : Fin 4, lam r * y r = 0 := by
      intro r
      rcases mul_eq_zero.mp (hy r) with h2 | hy0
      · rcases mul_eq_zero.mp h2 with h | h <;> simp [h]
      · simp [hy0]
    change (P * diagonal lam * P⁻¹).mulVec x = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdiag1 : (Matrix.diagonal lam).mulVec (P⁻¹.mulVec x) = 0 := by
      ext r; rw [Matrix.mulVec_diagonal]; exact hy1 r
    rw [hdiag1, Matrix.mulVec_zero]
  -- Properties of N: N * N = 0, ker N = {x | x 1 = 0 ∧ x 3 = 0}, im N ⊆ ker N
  have hN_mulVec : ∀ x : Fin 4 → ℂ, N.mulVec x = ![x 1, 0, x 3, 0] := by
    intro x; ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hN2 : ∀ x : Fin 4 → ℂ, N.mulVec (N.mulVec x) = 0 := by
    intro x; rw [hN_mulVec, hN_mulVec]; ext i; fin_cases i <;> simp
  let kerN : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker (Matrix.mulVecLin N)
  have hkerN_mem : ∀ x : Fin 4 → ℂ, x ∈ kerN ↔ x 1 = 0 ∧ x 3 = 0 := by
    intro x
    change N.mulVec x = 0 ↔ x 1 = 0 ∧ x 3 = 0
    rw [hN_mulVec]
    constructor
    · intro h; exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 2⟩
    · rintro ⟨h1, h3⟩; ext i; fin_cases i <;> simp [h1, h3]
  have hkerN_dim : Module.finrank ℂ kerN = 2 := by
    let e : (Fin 2 → ℂ) ≃ₗ[ℂ] kerN :=
      { toFun := fun f => ⟨![f 0, 0, f 1, 0], (hkerN_mem _).mpr ⟨rfl, rfl⟩⟩
        invFun := fun x => ![x.1 0, x.1 2]
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun ⟨x, hx⟩ => by
          obtain ⟨h1, h3⟩ := (hkerN_mem x).mp hx
          ext i; fin_cases i <;> simp [h1, h3]
        map_add' := fun f g => by ext i; fin_cases i <;> simp
        map_smul' := fun a f => by ext i; fin_cases i <;> simp }
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  -- Let W = K ⊓ K.comap N.mulVecLin. Then finrank W ≥ 2 and W ≤ kerN!
  let W := K ⊓ K.comap (Matrix.mulVecLin N)
  have hW_dim : 2 ≤ Module.finrank ℂ W := by
    have hcomap : 3 ≤ Module.finrank ℂ (K.comap (Matrix.mulVecLin N)) := by
      have h := LinearMap.finrank_range_add_finrank_ker (φ.comp (Matrix.mulVecLin N))
      have hr : Module.finrank ℂ (LinearMap.range (φ.comp (Matrix.mulVecLin N))) ≤ 1 := by
        calc _ ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℂ
      rw [Module.finrank_fin_fun] at h
      have hker_eq : LinearMap.ker (φ.comp (Matrix.mulVecLin N)) = K.comap (Matrix.mulVecLin N) := rfl
      rw [hker_eq] at h
      omega
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K (K.comap (Matrix.mulVecLin N))
    have hle4 : Module.finrank ℂ ↥(K ⊔ K.comap (Matrix.mulVecLin N)) ≤ 4 := by
      calc Module.finrank ℂ ↥(K ⊔ K.comap (Matrix.mulVecLin N))
          ≤ Module.finrank ℂ (Fin 4 → ℂ) := Submodule.finrank_le _
        _ = 4 := Module.finrank_fin_fun ℂ
    change 2 ≤ Module.finrank ℂ ↥(K ⊓ K.comap (Matrix.mulVecLin N))
    omega
  have hW_le_kerN : W ≤ kerN := by
    intro x ⟨hxK, hxNK⟩
    have hM2x : M.mulVec (M.mulVec x) = 0 := by
      rw [hM_eq_N x hxK, hM_eq_N (N.mulVec x) hxNK, hN2 x]
    have hMx : M.mulVec x = 0 := hM_ker2 x hM2x
    change N.mulVec x = 0
    rw [← hM_eq_N x hxK, hMx]
  have hW_eq_kerN : W = kerN := Submodule.eq_of_le_of_finrank_le hW_le_kerN (by omega)
  -- Therefore kerN = W ≤ K, so im N ⊆ kerN ⊆ K, hence K ≤ W = kerN!
  have hK_le_kerN : K ≤ kerN := by
    intro x hxK
    have hNx_mem : N.mulVec x ∈ K := by
      have hNx_kerN : N.mulVec x ∈ kerN := (hkerN_mem _).mpr (by rw [hN_mulVec]; exact ⟨rfl, rfl⟩)
      rw [← hW_eq_kerN] at hNx_kerN
      exact hNx_kerN.1
    have hxW : x ∈ W := ⟨hxK, hNx_mem⟩
    exact hW_le_kerN hxW
  have hle2 : Module.finrank ℂ K ≤ 2 := by
    calc Module.finrank ℂ K ≤ Module.finrank ℂ kerN := Submodule.finrank_mono hK_le_kerN
      _ = 2 := hkerN_dim
  omega

/-- Lower bound for all `u ∈ {0, 1, 2, 3, 4}` with `3 ≤ m ≤ n` and `u ≤ min 4 m`. -/
lemma lower_bound_of_le_min {m n u : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (hu : u ≤ min 4 m) :
    ∃ T : Holor ℂ [m, n, m * n - u], m * n - u ⌈/⌉ 2 ≤ T.cprank := by
  have hu4 : u ≤ 4 := le_trans hu (min_le_left _ _)
  have hum : u ≤ m := le_trans hu (min_le_right _ _)
  interval_cases u
  · -- u = 0: full space ⊤ has finrank m * n
    obtain ⟨T, hT⟩ := exists_holor_with_sliceSpan (p := m * n - 0)
      (⊤ : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ)) (by simp [finrank_matrix_eq])
    refine ⟨T, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := (cprank_le_iff_hasRankLe T T.cprank).mp le_rfl
    have hfr := hle.finrank_le
    rw [hT, finrank_top, finrank_matrix_eq] at hfr
    have h0 : (0 : ℕ) ⌈/⌉ 2 = 0 := by decide
    omega
  · -- u = 1: ker(E₀₀) has finrank m * n - 1
    let φ := tracePairing (Matrix.single (⟨0, by omega⟩ : Fin m) (⟨0, by omega⟩ : Fin n) (1 : ℂ))
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun f => f (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)) h0
      have h2 : φ (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) = 1 := by
        simp only [φ, tracePairing, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
        · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          apply Finset.sum_eq_zero; intro j _
          simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h2] at h1
      exact one_ne_zero h1
    have hdim : Module.finrank ℂ (LinearMap.ker φ) = m * n - 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      have hr : Module.finrank ℂ (LinearMap.range φ) = 1 := by
        have htop : LinearMap.range φ = ⊤ := by
          rw [eq_top_iff]
          intro z _
          obtain ⟨X, hX⟩ : ∃ X, φ X ≠ 0 := by
            by_contra h; push Not at h; exact hφ_ne (LinearMap.ext h)
          exact ⟨(z / φ X) • X, by simp [map_smul, div_mul_cancel₀ _ hX]⟩
        rw [htop, finrank_top, Module.finrank_self]
      rw [hr, finrank_matrix_eq] at h
      omega
    obtain ⟨T, hT⟩ := exists_holor_with_sliceSpan (p := m * n - 1) (LinearMap.ker φ) (by omega)
    refine ⟨T, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := (cprank_le_iff_hasRankLe T T.cprank).mp le_rfl
    have hfr := hle.finrank_le
    rw [hT, hdim] at hfr
    have h1 : (1 : ℕ) ⌈/⌉ 2 = 1 := by decide
    omega
  · -- u = 2: Bshouty block embedding of obstruction_2x2 (r = 2, s = 2)
    obtain ⟨W₀, hW₀_dim, hW₀_rank⟩ := obstruction_2x2
    obtain ⟨hW_dim, hW_rank⟩ := bshouty_block_lower_bound (m := m) (n := n)
      (by omega) (by omega) W₀ hW₀_rank
    have h2 : (2 : ℕ) ⌈/⌉ 2 = 1 := by decide
    have hmn4 : 4 ≤ m * n := by nlinarith
    obtain ⟨T, hT⟩ := exists_holor_with_sliceSpan (p := m * n - 2) _ (by rw [hW_dim, hW₀_dim]; omega)
    refine ⟨T, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := (cprank_le_iff_hasRankLe T T.cprank).mp le_rfl
    rw [hT] at hle
    exact hW_rank T.cprank (by omega) hle
  · -- u = 3: W = {X ∈ M_{m×n} : X 0 0 = 0, X 0 1 + X 1 0 = 0, X 2 2 = 0}
    -- Embed {X ∈ M_{3×3} : X 0 0 = 0, X 0 1 + X 1 0 = 0, X 2 2 = 0} via Bshouty!
    let W₃ : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
      { carrier := {X | X 0 0 = 0 ∧ X 0 1 + X 1 0 = 0 ∧ X 2 2 = 0}
        add_mem' := fun {X Y} hX hY => ⟨by simp [hX.1, hY.1],
          by simp only [Matrix.add_apply]; linear_combination hX.2.1 + hY.2.1,
          by simp [hX.2.2, hY.2.2]⟩
        zero_mem' := ⟨rfl, by simp, rfl⟩
        smul_mem' := fun c {X} hX => ⟨by simp [hX.1],
          by simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hX.2.1,
          by simp [hX.2.2]⟩ }
    have hW₃_dim : Module.finrank ℂ W₃ = 6 := by
      let ψ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 3 → ℂ) :=
        { toFun := fun X => ![X 0 0, X 0 1 + X 1 0, X 2 2]
          map_add' := fun X Y => by ext i; fin_cases i <;> simp; ring
          map_smul' := fun c X => by ext i; fin_cases i <;> simp; ring }
      have hker : LinearMap.ker ψ = W₃ := by
        ext X; simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
          Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
          Pi.zero_apply, IsEmpty.forall_iff, and_true]; rfl
      have hsurj : Function.Surjective ψ := by
        intro y
        refine ⟨!![y 0, y 1, 0; 0, 0, 0; 0, 0, y 2], ?_⟩
        ext i; fin_cases i <;> simp [ψ]
      have h := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
        finrank_matrix_eq] at h
      omega
    have hW₃_rank : ∀ d < 7, ¬ HasRankLe W₃ d := by
      intro d hd hrank
      have hle : 6 ≤ d := by have := hrank.finrank_le; omega
      have hd6 : d = 6 := by omega
      subst hd6
      rcases hrank with ⟨u, v, huv⟩
      let V := Submodule.span ℂ (Set.range fun t : Fin 6 => Matrix.vecMulVec (u t) (v t))
      have hV_dim : Module.finrank ℂ V ≤ 6 := finrank_span_range_le _
      have hV_eq : W₃ = V := Submodule.eq_of_le_of_finrank_le huv (by omega)
      have hgen0 : ∀ t : Fin 6, (Matrix.vecMulVec (u t) (v t)) 0 1 = 0 := by
        intro t
        have hmem : Matrix.vecMulVec (u t) (v t) ∈ W₃ := by
          rw [hV_eq]; exact Submodule.subset_span ⟨t, rfl⟩
        rcases mul_eq_zero.mp hmem.1 with hu0 | hv0
        · simp [Matrix.vecMulVec_apply, hu0]
        · have h01 := hmem.2.1
          simp only [Matrix.vecMulVec_apply] at h01 ⊢
          rw [hv0, mul_zero, add_zero] at h01
          exact h01
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
      have hM₁ : M₁ ∈ W₃ := ⟨by norm_num [M₁], by norm_num [M₁], by norm_num [M₁]⟩
      have hM₁_mem : M₁ ∈ V := huv hM₁
      rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hM₁_mem
      rcases hM₁_mem with ⟨c, hc⟩
      have h01 := congr_fun (congr_fun hc 0) 1
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hgen0, mul_zero,
        Finset.sum_const_zero] at h01
      norm_num [M₁] at h01
    obtain ⟨hW_dim, hW_rank⟩ := bshouty_block_lower_bound (m := m) (n := n)
      (by omega) (by omega) W₃ hW₃_rank
    have h3 : (3 : ℕ) ⌈/⌉ 2 = 2 := by decide
    have hmn9 : 9 ≤ m * n := by nlinarith
    obtain ⟨T, hT⟩ := exists_holor_with_sliceSpan (p := m * n - 3) _ (by rw [hW_dim, hW₃_dim]; omega)
    refine ⟨T, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := (cprank_le_iff_hasRankLe T T.cprank).mp le_rfl
    rw [hT] at hle
    exact hW_rank T.cprank (by omega) hle
  · -- u = 4 (here 4 ≤ m ≤ n): Bshouty block embedding of obstruction_4x2 (r = 4, s = 2)
    obtain ⟨W₀, hW₀_dim, hW₀_rank⟩ := obstruction_4x2
    obtain ⟨hW_dim, hW_rank⟩ := bshouty_block_lower_bound (m := m) (n := n)
      (by omega) (by omega) W₀ hW₀_rank
    have h4 : (4 : ℕ) ⌈/⌉ 2 = 2 := by decide
    have hmn8 : 8 ≤ m * n := by nlinarith
    obtain ⟨T, hT⟩ := exists_holor_with_sliceSpan (p := m * n - 4) _ (by rw [hW_dim, hW₀_dim]; omega)
    refine ⟨T, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle := (cprank_le_iff_hasRankLe T T.cprank).mp le_rfl
    rw [hT] at hle
    exact hW_rank T.cprank (by omega) hle

end LowerBounds

/-! ## Part 3: Upper Bound for Hyperplanes (u = 0, 1, 2) -/

section HyperplaneUpper

open Matrix

/-- Every nonzero `m × n` matrix `A` is equivalent (`P * A * Q`) to a diagonal `0-1` matrix
`diag(1, ..., 1, 0, ..., 0)` with `r = rank A` ones. -/
lemma exists_equiv_diag_ones {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (r : ℕ) (_ : r ≤ m) (_ : r ≤ n)
      (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * A * Q = Matrix.of fun i j => if i.1 = j.1 ∧ i.1 < r then 1 else 0 := by
  classical
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := Matrix.mulVecLin A
  let r := Module.finrank ℂ (LinearMap.range f)
  have hrm : r ≤ m := by
    calc r ≤ Module.finrank ℂ (Fin m → ℂ) := Submodule.finrank_le _
      _ = m := Module.finrank_fin_fun ℂ
  have hrn : r ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at h
    omega
  -- Choose a basis of ker f and extend to a basis of Fin n → ℂ, or simpler:
  -- Pick a complement U of ker f (dim U = r) and a complement V of range f (dim V = m - r)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hU_dim : Module.finrank ℂ U = r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) U
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at h2
    omega
  have hK_dim : Module.finrank ℂ (LinearMap.ker f) = n - r := by
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at h2
    omega
  let bU := Module.finBasisOfFinrankEq ℂ U hU_dim
  let bK := Module.finBasisOfFinrankEq ℂ (LinearMap.ker f) hK_dim
  -- Basis of Fin n → ℂ: first r vectors from bU, last n - r from bK
  let e_n : Fin n ≃ Fin r ⊕ Fin (n - r) :=
    (finCongr (by omega : n = r + (n - r))).trans finSumFinEquiv.symm
  let b_dom_sum : Module.Basis (Fin r ⊕ Fin (n - r)) ℂ (Fin n → ℂ) :=
    (Module.Basis.prod bU bK).map (Submodule.prodEquivOfIsCompl U (LinearMap.ker f) hU.symm)
  let b_dom : Module.Basis (Fin n) ℂ (Fin n → ℂ) := b_dom_sum.reindex e_n.symm
  -- On Fin m → ℂ: first r vectors are f (bU t), last m - r from complement V of range f
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hV_dim : Module.finrank ℂ V = m - r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) V
    rw [hV.sup_eq_top, hV.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    omega
  -- f restricts to a linear equiv U ≃ₗ range f
  have hfU_inj : Function.Injective (f.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxK : x.1 ∈ LinearMap.ker f := hx
    have hx0 : x.1 ∈ LinearMap.ker f ⊓ U := ⟨hxK, x.2⟩
    rw [hU.inf_eq_bot] at hx0
    exact Subtype.ext hx0
  let fU_eq : U ≃ₗ[ℂ] LinearMap.range f :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨f x.1, ⟨x.1, rfl⟩⟩
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
      ⟨fun x y h => hfU_inj (by simpa [Subtype.ext_iff] using h), by
        rintro ⟨_, ⟨x, rfl⟩⟩
        have htop : x ∈ LinearMap.ker f ⊔ U := by rw [hU.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at htop
        rcases htop with ⟨k, hk, u, hu, rfl⟩
        refine ⟨⟨u, hu⟩, ?_⟩
        ext; simp [LinearMap.mem_ker.mp hk]⟩
  let bR : Module.Basis (Fin r) ℂ (LinearMap.range f) := bU.map fU_eq
  let bV := Module.finBasisOfFinrankEq ℂ V hV_dim
  let e_m : Fin m ≃ Fin r ⊕ Fin (m - r) :=
    (finCongr (by omega : m = r + (m - r))).trans finSumFinEquiv.symm
  let b_cod_sum : Module.Basis (Fin r ⊕ Fin (m - r)) ℂ (Fin m → ℂ) :=
    (Module.Basis.prod bR bV).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) V hV)
  let b_cod : Module.Basis (Fin m) ℂ (Fin m → ℂ) := b_cod_sum.reindex e_m.symm
  -- Matrix of f in bases b_dom and b_cod is diag(I_r, 0)!
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b_dom j i
  let Pinv : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => b_cod j i
  have hQ_unit : IsUnit Q.det := by
    have hli : LinearIndependent ℂ (fun j => fun i => Q i j) := b_dom.linearIndependent
    have hdet : Q.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hcomb : ∑ j : Fin n, w j • (fun i => Q i j) = 0 := by
        ext i
        have hi := congr_fun hw i
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      exact hw0 (funext (Fintype.linearIndependent_iff.mp hli w hcomb))
    exact isUnit_iff_ne_zero.mpr hdet
  have hPinv_unit : IsUnit Pinv.det := by
    have hli : LinearIndependent ℂ (fun j => fun i => Pinv i j) := b_cod.linearIndependent
    have hdet : Pinv.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hcomb : ∑ j : Fin m, w j • (fun i => Pinv i j) = 0 := by
        ext i
        have hi := congr_fun hw i
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      exact hw0 (funext (Fintype.linearIndependent_iff.mp hli w hcomb))
    exact isUnit_iff_ne_zero.mpr hdet
  let P := Pinv⁻¹
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_nonsing_inv]
    exact hPinv_unit.ringInverse
  refine ⟨r, hrm, hrn, P, Q, hP_unit, hQ_unit, ?_⟩
  -- Equivalently A * Q = Pinv * D
  let D : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => if i.1 = j.1 ∧ i.1 < r then 1 else 0
  have hAQ : A * Q = Pinv * D := by
    ext i j
    have hcol : (A * Q).mulVec (Pi.single j 1) = (Pinv * D).mulVec (Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hQj : Q.mulVec (Pi.single j 1) = b_dom j := by
        ext a; simp [Matrix.mulVec, dotProduct, Q, Pi.single_apply]
      rw [hQj]
      by_cases hj : j.1 < r
      · have hDj : D.mulVec (Pi.single j 1) = Pi.single ⟨j.1, lt_of_lt_of_le hj hrm⟩ 1 := by
          ext a
          simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Pi.single_apply]
          by_cases ha : a.1 = j.1
          · have ha' : a = ⟨j.1, lt_of_lt_of_le hj hrm⟩ := Fin.ext ha
            simp [ha', hj]
          · have ha' : a ≠ ⟨j.1, lt_of_lt_of_le hj hrm⟩ := fun h => ha (congr_arg Fin.val h)
            simp [ha, ha']
        rw [hDj]
        have hPcol : Pinv.mulVec (Pi.single ⟨j.1, lt_of_lt_of_le hj hrm⟩ 1) =
            b_cod ⟨j.1, lt_of_lt_of_le hj hrm⟩ := by
          ext a; simp [Matrix.mulVec, dotProduct, Pinv, Pi.single_apply]
        rw [hPcol]
        -- Both sides equal f (bU ⟨j.1, hj⟩)
        have he_n : e_n j = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective
          simp [e_n, Fin.ext_iff]
        have he_m : e_m ⟨j.1, lt_of_lt_of_le hj hrm⟩ = Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective
          simp [e_m]
        have hdom_eq : b_dom j = (bU ⟨j.1, hj⟩).1 := by
          simp [b_dom, b_dom_sum, he_n]
        have hcod_eq : b_cod ⟨j.1, lt_of_lt_of_le hj hrm⟩ = f (bU ⟨j.1, hj⟩).1 := by
          simp [b_cod, b_cod_sum, he_m, bR]
          rfl
        rw [hdom_eq, hcod_eq]; rfl
      · have hDj : D.mulVec (Pi.single j 1) = 0 := by
          ext a
          simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply]
          split_ifs with h
          · exfalso; omega
          · rfl
        rw [hDj, Matrix.mulVec_zero]
        have he_n : e_n j = Sum.inr ⟨j.1 - r, by omega⟩ := by
          apply finSumFinEquiv.injective
          simp only [e_n, Equiv.trans_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right,
            finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
          omega
        have hdom_eq : b_dom j = (bK ⟨j.1 - r, by omega⟩).1 := by
          simp [b_dom, b_dom_sum, he_n]
        rw [hdom_eq]
        exact LinearMap.mem_ker.mp (bK ⟨j.1 - r, by omega⟩).2
    have := congr_fun hcol i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  calc P * A * Q = Pinv⁻¹ * (A * Q) := by rw [Matrix.mul_assoc]
    _ = Pinv⁻¹ * (Pinv * D) := by rw [hAQ]
    _ = D := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPinv_unit, Matrix.one_mul]

/-- Every hyperplane `ker (tracePairing A)` (`A ≠ 0`) has `HasRankLe (ker (tracePairing A)) (m * n - 1)`. -/
lemma hyperplane_hasRankLe {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hA : A ≠ 0) :
    HasRankLe (LinearMap.ker (tracePairing A)) (m * n - 1) := by
  obtain ⟨r, hrm, hrn, P, Q, hP, hQ, hPAQ⟩ := exists_equiv_diag_ones A
  have hr_pos : 1 ≤ r := by
    by_contra h0
    push Not at h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hPAQ0 : P * A * Q = 0 := by
      rw [hPAQ]; ext i j; simp
    have hA0 : A = 0 := by
      calc A = (P⁻¹ * P) * A * (Q * Q⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
              Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹ * (P * A * Q) * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPAQ0, Matrix.mul_zero, Matrix.zero_mul]
    exact hA hA0
  -- Transform ker(tracePairing A) by X ↦ (P⁻¹)ᵀ * X * (Q⁻¹)ᵀ, which maps it to ker(tracePairing D)
  let D : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => if i.1 = j.1 ∧ i.1 < r then 1 else 0
  have hmap : (LinearMap.ker (tracePairing A)).map (mulLeftRightLin P⁻¹ᵀ Q⁻¹ᵀ) ≤
      LinearMap.ker (tracePairing D) := by
    rintro _ ⟨X, hX, rfl⟩
    change tracePairing D (P⁻¹ᵀ * X * Q⁻¹ᵀ) = 0
    have htr : tracePairing D (P⁻¹ᵀ * X * Q⁻¹ᵀ) = tracePairing (P * A * Q) (P⁻¹ᵀ * X * Q⁻¹ᵀ) := by
      rw [hPAQ]
    rw [htr]
    -- tr((P A Q)ᵀ (P⁻¹ᵀ X Q⁻¹ᵀ)) = tr(Qᵀ Aᵀ Pᵀ P⁻¹ᵀ X Q⁻¹ᵀ) = tr(Aᵀ X) = 0
    have hcalc : ∀ (B Y : Matrix (Fin m) (Fin n) ℂ),
        tracePairing B Y = Matrix.trace (Bᵀ * Y) := by
      intro B Y
      simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [hcalc]
    have hPinvT : Pᵀ * P⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP, Matrix.transpose_one]
    have hQinvT : Q⁻¹ᵀ * Qᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
    calc Matrix.trace ((P * A * Q)ᵀ * (P⁻¹ᵀ * X * Q⁻¹ᵀ))
        = Matrix.trace (Qᵀ * Aᵀ * Pᵀ * (P⁻¹ᵀ * X * Q⁻¹ᵀ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.trace (Qᵀ * (Aᵀ * (Pᵀ * P⁻¹ᵀ) * X * Q⁻¹ᵀ)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Aᵀ * X * Q⁻¹ᵀ) * Qᵀ) := by
          rw [hPinvT, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = Matrix.trace (Aᵀ * X * (Q⁻¹ᵀ * Qᵀ)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Aᵀ * X) := by rw [hQinvT, Matrix.mul_one]
      _ = tracePairing A X := (hcalc A X).symm
      _ = 0 := hX
  -- Show ker(tracePairing D) has rank ≤ m * n - 1
  have hD_rank : HasRankLe (LinearMap.ker (tracePairing D)) (m * n - 1) := by
    -- Spanning set: all E_{ij} for (i, j) ≠ (0, 0) and not (t, t) with 1 ≤ t < r,
    -- plus (e₀ + e_t)(e₀ - e_t)ᵀ for 1 ≤ t < r. Total: m * n - 1 rank-1 matrices!
    let S : Finset (Fin m × Fin n) := Finset.univ.erase (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hS_card : S.card = m * n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    let eS : Fin (m * n - 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
    let u : Fin (m * n - 1) → Fin m → ℂ := fun k =>
      let p := (eS k).1
      if p.1.1 = p.2.1 ∧ p.1.1 < r then Pi.single ⟨0, by omega⟩ 1 + Pi.single p.1 1
      else Pi.single p.1 1
    let v : Fin (m * n - 1) → Fin n → ℂ := fun k =>
      let p := (eS k).1
      if p.1.1 = p.2.1 ∧ p.1.1 < r then Pi.single ⟨0, by omega⟩ 1 - Pi.single p.2 1
      else Pi.single p.2 1
    refine ⟨u, v, ?_⟩
    let sp := Submodule.span ℂ (Set.range fun k => Matrix.vecMulVec (u k) (v k))
    -- First show every non-diagonal-in-r matrix unit E_{ij} is in sp
    have hE_mem : ∀ (i : Fin m) (j : Fin n), ¬(i.1 = j.1 ∧ i.1 < r) →
        Matrix.single i j (1 : ℂ) ∈ sp := by
      intro i j hij
      have hpS : (i, j) ∈ S := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hi0 : i.1 = 0 := congr_arg (fun q : Fin m × Fin n => q.1.1) heq
        have hj0 : j.1 = 0 := congr_arg (fun q : Fin m × Fin n => q.2.1) heq
        exact hij ⟨by omega, by omega⟩
      have hgen : Matrix.vecMulVec (u (eS.symm ⟨(i, j), hpS⟩)) (v (eS.symm ⟨(i, j), hpS⟩)) =
          Matrix.single i j 1 := by
        simp [u, v, hij, single_eq_vecMulVec]
      rw [← hgen]
      exact Submodule.subset_span ⟨eS.symm ⟨(i, j), hpS⟩, rfl⟩
    -- Next show E_{tt} - E_{00} ∈ sp for 1 ≤ t < r
    have hdiff_mem : ∀ (t : ℕ) (ht0 : 1 ≤ t) (htr : t < r),
        Matrix.single ⟨t, by omega⟩ ⟨t, by omega⟩ (1 : ℂ) -
        Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ (1 : ℂ) ∈ sp := by
      intro t ht0 htr
      let it : Fin m := ⟨t, by omega⟩
      let jt : Fin n := ⟨t, by omega⟩
      let i0 : Fin m := ⟨0, by omega⟩
      let j0 : Fin n := ⟨0, by omega⟩
      have hpS : (it, jt) ∈ S := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congr_arg (fun q : Fin m × Fin n => q.1.1) heq
        dsimp [it] at this; omega
      have hgen : Matrix.vecMulVec (u (eS.symm ⟨(it, jt), hpS⟩)) (v (eS.symm ⟨(it, jt), hpS⟩)) =
          Matrix.single i0 j0 1 - Matrix.single i0 jt 1 +
          Matrix.single it j0 1 - Matrix.single it jt 1 := by
        have hcond : it.1 = jt.1 ∧ it.1 < r := ⟨rfl, htr⟩
        have hu_eq : u (eS.symm ⟨(it, jt), hpS⟩) = Pi.single i0 1 + Pi.single it 1 := by
          simp [u, it, jt, i0, htr]
        have hv_eq : v (eS.symm ⟨(it, jt), hpS⟩) = Pi.single j0 1 - Pi.single jt 1 := by
          simp [v, it, jt, j0, htr]
        rw [hu_eq, hv_eq]
        ext a b
        simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.sub_apply, Matrix.sub_apply,
          Matrix.add_apply, single_eq_vecMulVec]
        ring
      have hgen_mem : Matrix.single i0 j0 (1 : ℂ) - Matrix.single i0 jt 1 +
          Matrix.single it j0 1 - Matrix.single it jt 1 ∈ sp := by
        rw [← hgen]; exact Submodule.subset_span ⟨eS.symm ⟨(it, jt), hpS⟩, rfl⟩
      have h0t : Matrix.single i0 jt (1 : ℂ) ∈ sp := hE_mem i0 jt (by dsimp [i0, jt]; omega)
      have ht0' : Matrix.single it j0 (1 : ℂ) ∈ sp := hE_mem it j0 (by dsimp [i0, jt, it, j0]; omega)
      have heq : Matrix.single it jt (1 : ℂ) - Matrix.single i0 j0 1 =
          -(Matrix.single i0 j0 1 - Matrix.single i0 jt 1 +
            Matrix.single it j0 1 - Matrix.single it jt 1) -
          Matrix.single i0 jt 1 + Matrix.single it j0 1 := by
        ext a b; simp; ring
      rw [heq]
      exact sp.add_mem (sp.sub_mem (sp.neg_mem hgen_mem) h0t) ht0'
    -- Now decompose any X ∈ ker(tracePairing D)
    intro X hX
    have htr0 : ∑ t : Fin r, X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ = 0 := by
      have h0 : tracePairing D X = 0 := hX
      simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, D, Matrix.of_apply] at h0
      rw [← h0]
      symm
      calc ∑ i : Fin m, ∑ j : Fin n, (if i.1 = j.1 ∧ i.1 < r then (1 : ℂ) else 0) * X i j
          = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r),
              ∑ j : Fin n, (if i.1 = j.1 ∧ i.1 < r then (1 : ℂ) else 0) * X i j := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i _ hi
            have hni : ¬ i.1 < r := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            apply Finset.sum_eq_zero; intro j _; simp [hni]
        _ = ∑ t : Fin r, X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ := by
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h)
            · intro t _; exact ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
            · intro i hi
              have hlt : i.1 < r := (Finset.mem_filter.mp hi).2
              rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin n)]
              · simp [hlt]
              · intro j _ hne
                have : i.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
    have hX_decomp : X =
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => ¬(p.1.1 = p.2.1 ∧ p.1.1 < r)),
          X p.1 p.2 • Matrix.single p.1 p.2 1) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin r => 1 ≤ t.1),
          X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ •
            (Matrix.single ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ 1 -
             Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, Matrix.single_apply]
      by_cases hij : i.1 = j.1 ∧ i.1 < r
      · have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => ¬(p.1.1 = p.2.1 ∧ p.1.1 < r)),
            X p.1 p.2 * if p.1 = i ∧ p.2 = j then (1 : ℂ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have hnot := (Finset.mem_filter.mp hp).2
          by_cases hpeq : p.1 = i ∧ p.2 = j
          · exfalso; rw [hpeq.1, hpeq.2] at hnot; exact hnot hij
          · simp [hpeq]
        rw [h1, zero_add]
        by_cases hi0 : i.1 = 0
        · have hj0 : j.1 = 0 := by omega
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          simp only [hi_eq, hj_eq]
          have hsum2 : (∑ t ∈ Finset.univ.filter (fun t : Fin r => 1 ≤ t.1),
              X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ *
                ((if (⟨t.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ ∧ (⟨t.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ then (1 : ℂ) else 0) -
                 (if True ∧ True then 1 else 0))) =
              - ∑ t ∈ Finset.univ.filter (fun t : Fin r => 1 ≤ t.1),
                X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t ht
            have ht1 : 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
            have hne : (⟨t.1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h => by
              have := congr_arg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hsum2]
          have hsplit : ∑ t : Fin r, X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ =
              X ⟨0, by omega⟩ ⟨0, by omega⟩ +
              ∑ t ∈ Finset.univ.filter (fun t : Fin r => 1 ≤ t.1),
                X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))]
            congr 1
            apply Finset.sum_congr
            · ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
                true_and]; omega
            · intro _ _; rfl
          linear_combination -hsplit + htr0
        · have hi1 : 1 ≤ i.1 := by omega
          rw [Finset.sum_eq_single (⟨i.1, hij.2⟩ : Fin r)]
          · have hne : (⟨0, by omega⟩ : Fin m) ≠ i := fun h => hi0 (congr_arg Fin.val h).symm
            have hj_eq : (⟨i.1, by omega⟩ : Fin n) = j := Fin.ext hij.1
            simp [hne, hj_eq]
          · intro t ht hne
            have hti : (⟨t.1, by omega⟩ : Fin m) ≠ i := fun h =>
              hne (Fin.ext (congr_arg Fin.val h : t.1 = i.1))
            have h0i : (⟨0, by omega⟩ : Fin m) ≠ i := fun h => hi0 (congr_arg Fin.val h).symm
            simp [hti, h0i]
          · intro hmem
            exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩)
      · have h2 : (∑ t ∈ Finset.univ.filter (fun t : Fin r => 1 ≤ t.1),
            X ⟨t.1, by omega⟩ ⟨t.1, by omega⟩ *
              ((if (⟨t.1, by omega⟩ : Fin m) = i ∧ (⟨t.1, by omega⟩ : Fin n) = j then (1 : ℂ) else 0) -
               (if (⟨0, by omega⟩ : Fin m) = i ∧ (⟨0, by omega⟩ : Fin n) = j then 1 else 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          have h1' : ¬((⟨t.1, by omega⟩ : Fin m) = i ∧ (⟨t.1, by omega⟩ : Fin n) = j) := by
            rintro ⟨h1, h2⟩
            exact hij ⟨by rw [← h1, ← h2], by rw [← h1]; exact t.2⟩
          have h0' : ¬((⟨0, by omega⟩ : Fin m) = i ∧ (⟨0, by omega⟩ : Fin n) = j) := by
            rintro ⟨h1, h2⟩
            exact hij ⟨by rw [← h1, ← h2], by rw [← h1]; exact hr_pos⟩
          simp [h1', h0']
        rw [h2, add_zero]
        rw [Finset.sum_eq_single (i, j)]
        · simp
        · intro p _ hne
          have : ¬(p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp [this]
        · intro hmem
          exfalso; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    rw [hX_decomp]
    apply sp.add_mem
    · exact sp.sum_mem fun p hp => sp.smul_mem _ (hE_mem p.1 p.2 (Finset.mem_filter.mp hp).2)
    · exact sp.sum_mem fun t ht => sp.smul_mem _ (hdiff_mem t.1 (Finset.mem_filter.mp ht).2 t.2)
  have hPinvT_unit : IsUnit (P⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hP.ringInverse
  have hQinvT_unit : IsUnit (Q⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hQ.ringInverse
  exact HasRankLe.of_mulLeftRight hPinvT_unit hQinvT_unit (hD_rank.mono hmap)

/-- Upper bound for any subspace `W` of `finrank W ≤ m * n - 1` (covers `u = 1` and `u = 2`). -/
lemma hasRankLe_of_finrank_le_sub_one {m n : ℕ}
    (W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hdim : Module.finrank ℂ W ≤ m * n - 1) (hmn : 1 ≤ m * n) :
    HasRankLe W (m * n - 1) := by
  -- Since finrank W < m * n, there exists a nonzero A with W ≤ ker(tracePairing A)
  let Φ : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] (W →ₗ[ℂ] ℂ) :=
    { toFun := fun A => (tracePairing A).comp W.subtype
      map_add' := fun A B => by
        ext ⟨X, _⟩; simp [tracePairing, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext ⟨X, _⟩; simp [tracePairing, Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Φ) := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    have hr : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ W := by
      calc Module.finrank ℂ (LinearMap.range Φ)
          ≤ Module.finrank ℂ (W →ₗ[ℂ] ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ W := Subspace.dual_finrank_eq
    rw [finrank_matrix_eq] at h
    omega
  obtain ⟨⟨A, hA_mem⟩, hA_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hA0 : A ≠ 0 := fun h => hA_ne (Subtype.ext h)
  have hW_le : W ≤ LinearMap.ker (tracePairing A) := by
    intro X hX
    have := LinearMap.congr_fun hA_mem ⟨X, hX⟩
    exact this
  exact (hyperplane_hasRankLe A hA0).mono hW_le

end HyperplaneUpper

/-! ## Part 4: Atkinson–Stephens Dimension Reduction -/

section AtkinsonStephens

open Matrix

/-- Avoidance of finitely many proper subspaces of a `ℂ`-vector space. -/
lemma exists_not_mem_finset_submodules {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Submodule ℂ V)) (hS : ∀ H ∈ S, H ≠ ⊤) :
    ∃ y : V, ∀ H ∈ S, y ∉ H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert H S hH ih =>
    obtain ⟨y₀, hy₀⟩ := ih (fun H' hH' => hS H' (Finset.mem_insert_of_mem hH'))
    by_cases hyH : y₀ ∉ H
    · refine ⟨y₀, ?_⟩
      intro H' hH'
      rcases Finset.mem_insert.mp hH' with rfl | hmem
      · exact hyH
      · exact hy₀ H' hmem
    · push Not at hyH
      have hH_ne : H ≠ ⊤ := hS H (Finset.mem_insert_self H S)
      obtain ⟨z, hzH⟩ : ∃ z : V, z ∉ H := by
        by_contra h
        push Not at h
        exact hH_ne (eq_top_iff.mpr fun x _ => h x)
      -- For each H' ∈ S, at most one scalar c ∈ ℂ satisfies z + c • y₀ ∈ H'
      let bad : Finset ℂ := S.biUnion fun H' =>
        if h : ∃ c : ℂ, z + c • y₀ ∈ H' then {Classical.choose h} else ∅
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨z + c • y₀, ?_⟩
      intro H' hH'
      rcases Finset.mem_insert.mp hH' with rfl | hmem
      · intro hzin
        have : z = (z + c • y₀) - c • y₀ := by abel
        rw [this] at hzH
        exact hzH (Submodule.sub_mem H' hzin (H'.smul_mem c hyH))
      · intro hzin
        have hex : ∃ c' : ℂ, z + c' • y₀ ∈ H' := ⟨c, hzin⟩
        let c₀ := Classical.choose hex
        have hc₀ : z + c₀ • y₀ ∈ H' := Classical.choose_spec hex
        have hdiff : (c - c₀) • y₀ ∈ H' := by
          have : (c - c₀) • y₀ = (z + c • y₀) - (z + c₀ • y₀) := by module
          rw [this]
          exact Submodule.sub_mem H' hzin hc₀
        by_cases hcc : c = c₀
        · apply hc
          rw [Finset.mem_biUnion]
          refine ⟨H', hmem, ?_⟩
          simp [hex, hcc, c₀]
        · have hne : c - c₀ ≠ 0 := sub_ne_zero.mpr hcc
          have hyin : y₀ ∈ H' := by
            have : y₀ = (c - c₀)⁻¹ • ((c - c₀) • y₀) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [this]
            exact H'.smul_mem _ hdiff
          exact hy₀ H' hmem hyin

/-- Over `ℂ`, given `m` nonzero vectors `v : Fin m → Fin n → ℂ`, there exists `y : Fin n → ℂ`
not orthogonal to any `v i`. -/
lemma exists_vec_not_orthogonal {m n : ℕ} (v : Fin m → Fin n → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ y : Fin n → ℂ, ∀ i : Fin m, ∑ j : Fin n, v i j * y j ≠ 0 := by
  classical
  let φ : Fin m → ((Fin n → ℂ) →ₗ[ℂ] ℂ) := fun i =>
    { toFun := fun y => ∑ j : Fin n, v i j * y j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  let S : Finset (Submodule ℂ (Fin n → ℂ)) := Finset.univ.image fun i => LinearMap.ker (φ i)
  have hS : ∀ H ∈ S, H ≠ ⊤ := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨i, _, rfl⟩
    intro htop
    have hvi : ∃ j : Fin n, v i j ≠ 0 := by
      by_contra h; push Not at h; exact hv i (funext h)
    rcases hvi with ⟨j, hj⟩
    have hmem : Pi.single j (1 : ℂ) ∈ LinearMap.ker (φ i) := by rw [htop]; trivial
    have h0 : φ i (Pi.single j 1) = 0 := hmem
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact hj h0
  obtain ⟨y, hy⟩ := exists_not_mem_finset_submodules S hS
  refine ⟨y, fun i => ?_⟩
  have hnot := hy (LinearMap.ker (φ i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  exact hnot

/-- Enlarge a subspace `W` of `finrank W ≤ d ≤ finrank V` to a subspace `W₁ ≥ W` of `finrank W₁ = d`. -/
lemma exists_ge_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) (d : ℕ) (hW : Module.finrank ℂ W ≤ d) (hd : d ≤ Module.finrank ℂ V) :
    ∃ W₁ : Submodule ℂ V, W ≤ W₁ ∧ Module.finrank ℂ W₁ = d := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  have hC_dim : Module.finrank ℂ C = Module.finrank ℂ V - Module.finrank ℂ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  let bC := Module.finBasis ℂ C
  let k := d - Module.finrank ℂ W
  have hk : k ≤ Module.finrank ℂ C := by omega
  let U : Submodule ℂ V :=
    Submodule.span ℂ (Set.range fun t : Fin k => (bC ⟨t.1, lt_of_lt_of_le t.2 hk⟩).1)
  have hU_le_C : U ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact (bC ⟨t.1, lt_of_lt_of_le t.2 hk⟩).2
  have hU_ind : LinearIndependent ℂ (fun t : Fin k => (bC ⟨t.1, lt_of_lt_of_le t.2 hk⟩).1) := by
    have h1 : LinearIndependent ℂ (fun t : Fin k => bC ⟨t.1, lt_of_lt_of_le t.2 hk⟩) :=
      bC.linearIndependent.comp (fun t : Fin k => ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        (fun a b h => Fin.ext (congr_arg (Fin.val : Fin (Module.finrank ℂ C) → ℕ) h))
    exact LinearIndependent.map' h1 C.subtype (Submodule.ker_subtype C)
  have hU_dim : Module.finrank ℂ U = k := by
    rw [finrank_span_eq_card hU_ind, Fintype.card_fin]
  have hinf : W ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ W ⊓ C := ⟨hx.1, hU_le_C hx.2⟩
    rwa [hC.inf_eq_bot] at this
  refine ⟨W ⊔ U, le_sup_left, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hinf, finrank_bot, add_zero, hU_dim] at hsup
  omega

/-- Extend a nonzero vector `y : Fin (n' + 1) → ℂ` to an invertible `(n' + 1) × (n' + 1)` matrix `Q`
whose last column is `y`. -/
lemma exists_invertible_last_col {n' : ℕ} (y : Fin (n' + 1) → ℂ) (hy : y ≠ 0) :
    ∃ Q : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ,
      IsUnit Q.det ∧ ∀ i : Fin (n' + 1), Q i (Fin.last n') = y i := by
  classical
  let L : Submodule ℂ (Fin (n' + 1) → ℂ) := Submodule.span ℂ {y}
  have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hy
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  have hC_dim : Module.finrank ℂ C = n' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hL_dim,
      Module.finrank_fin_fun] at h
    omega
  let bC := Module.finBasisOfFinrankEq ℂ C hC_dim
  let cols : Fin (n' + 1) → (Fin (n' + 1) → ℂ) := Fin.snoc (fun j : Fin n' => (bC j).1) y
  have hcols_ind : LinearIndependent ℂ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hsumC : ∑ j : Fin n', g j.castSucc • (bC j).1 ∈ C :=
      C.sum_mem fun j _ => C.smul_mem _ (bC j).2
    have hyL : g (Fin.last n') • y ∈ L :=
      L.smul_mem _ (Submodule.subset_span (Set.mem_singleton y))
    have hlast_eq : -(g (Fin.last n') • y) = ∑ j : Fin n', g j.castSucc • (bC j).1 := by
      have : (∑ j : Fin n', g j.castSucc • (bC j).1) + g (Fin.last n') • y = 0 := by
        simpa [cols, Fin.snoc_castSucc, Fin.snoc_last] using hg
      exact eq_neg_of_add_eq_zero_left this |>.symm
    have hmem_inf : g (Fin.last n') • y ∈ L ⊓ C := by
      refine ⟨hyL, ?_⟩
      have : g (Fin.last n') • y = - (-(g (Fin.last n') • y)) := (neg_neg _).symm
      rw [this, hlast_eq]
      exact C.neg_mem hsumC
    rw [hC.inf_eq_bot] at hmem_inf
    have hlast0 : g (Fin.last n') = 0 := by
      rcases smul_eq_zero.mp hmem_inf with h | h
      · exact h
      · exact absurd h hy
    have hC0 : ∑ j : Fin n', g j.castSucc • bC j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      have : (∑ j : Fin n', g j.castSucc • (bC j).1) + g (Fin.last n') • y = 0 := by
        simpa [cols, Fin.snoc_castSucc, Fin.snoc_last] using hg
      simpa [hlast0] using this
    have hcast0 : ∀ j : Fin n', g j.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp bC.linearIndependent (fun j => g j.castSucc) hC0
    intro j
    refine Fin.lastCases ?_ ?_ j
    · exact hlast0
    · exact hcast0
  let Q : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℂ := Matrix.of fun i j => cols j i
  have hQ_unit : IsUnit Q.det := by
    have hdet : Q.det ≠ 0 := by
      intro h0
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hcomb : ∑ j : Fin (n' + 1), w j • cols j = 0 := by
        ext i
        have hi := congr_fun hw i
        simpa [Q, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      exact hw0 (funext (Fintype.linearIndependent_iff.mp hcols_ind w hcomb))
    exact isUnit_iff_ne_zero.mpr hdet
  refine ⟨Q, hQ_unit, fun i => ?_⟩
  simp [Q, cols, Fin.snoc_last]

/-- One-step Atkinson–Stephens column reduction: if every subspace of `M_{m×n'}` of dimension
`≤ m * n' - k` has rank `≤ r'`, and `k ≤ n'`, then every subspace of `M_{m×(n'+1)}` of dimension
`≤ m * (n' + 1) - k` has rank `≤ m + r'`. -/
lemma atkinson_stephens_col_step {m n' k r' : ℕ} (hm : 1 ≤ m) (hk : k ≤ n')
    (hIH : ∀ W' : Submodule ℂ (Matrix (Fin m) (Fin n') ℂ),
      Module.finrank ℂ W' ≤ m * n' - k → HasRankLe W' r')
    (W : Submodule ℂ (Matrix (Fin m) (Fin (n' + 1)) ℂ))
    (hW : Module.finrank ℂ W ≤ m * (n' + 1) - k) :
    HasRankLe W (m + r') := by
  classical
  have hmn_ge : k ≤ m * (n' + 1) := by nlinarith
  -- Enlarge W to W₁ of exact dimension m * (n' + 1) - k
  obtain ⟨W₁, hW_le, hW₁_dim⟩ := exists_ge_finrank_eq W (m * (n' + 1) - k) hW
    (by rw [finrank_matrix_eq]; omega)
  suffices hW₁ : HasRankLe W₁ (m + r') from hW₁.mono hW_le
  -- For each row i : Fin m, find a nonzero v i : Fin (n' + 1) → ℂ with vecMulVec (e_i) (v i) ∈ W₁
  have hrow : ∀ i : Fin m, ∃ v : Fin (n' + 1) → ℂ,
      v ≠ 0 ∧ Matrix.vecMulVec (Pi.single i 1) v ∈ W₁ := by
    intro i
    let rowMap : (Fin (n' + 1) → ℂ) →ₗ[ℂ] Matrix (Fin m) (Fin (n' + 1)) ℂ :=
      { toFun := fun v => Matrix.vecMulVec (Pi.single i 1) v
        map_add' := fun u v => by ext a b; simp [Matrix.vecMulVec_apply, mul_add]
        map_smul' := fun c v => by ext a b; simp [Matrix.vecMulVec_apply, mul_left_comm] }
    have hrow_inj : Function.Injective rowMap := by
      intro u v huv
      ext j
      have := congr_fun (congr_fun huv i) j
      simpa [rowMap, Matrix.vecMulVec_apply] using this
    let R := LinearMap.range rowMap
    have hR_dim : Module.finrank ℂ R = n' + 1 := by
      rw [LinearMap.finrank_range_of_inj hrow_inj, Module.finrank_fin_fun]
    have hinf_pos : 0 < Module.finrank ℂ ↥(R ⊓ W₁) := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq R W₁
      have hle : Module.finrank ℂ ↥(R ⊔ W₁) ≤ m * (n' + 1) := by
        calc Module.finrank ℂ ↥(R ⊔ W₁)
            ≤ Module.finrank ℂ (Matrix (Fin m) (Fin (n' + 1)) ℂ) := Submodule.finrank_le _
          _ = m * (n' + 1) := finrank_matrix_eq
      omega
    obtain ⟨⟨X, hX⟩, hX_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hinf_pos
    rcases hX.1 with ⟨v, hvX⟩
    refine ⟨v, ?_, by change rowMap v ∈ W₁; rw [hvX]; exact hX.2⟩
    intro hv0
    have hX0 : X = 0 := by rw [← hvX, hv0]; exact map_zero rowMap
    exact hX_ne (Subtype.ext hX0)
  choose v hv_ne hv_mem using hrow
  -- Pick y : Fin (n' + 1) → ℂ not orthogonal to any v i
  obtain ⟨y, hy⟩ := exists_vec_not_orthogonal v hv_ne
  have hy_ne : y ≠ 0 := by
    intro hy0
    have := hy ⟨0, hm⟩
    simp [hy0] at this
  -- Extend y to an invertible matrix Q whose last column is y
  obtain ⟨Q, hQ_unit, hQ_last⟩ := exists_invertible_last_col y hy_ne
  -- Transform W₁ by right multiplication by Q: W₂ = W₁.map (mulLeftRightLin 1 Q)
  let W₂ := W₁.map (mulLeftRightLin (1 : Matrix (Fin m) (Fin m) ℂ) Q)
  suffices hW₂ : HasRankLe W₂ (m + r') by
    exact HasRankLe.of_mulLeftRight (by simp) hQ_unit hW₂
  have hW₂_dim : Module.finrank ℂ W₂ = m * (n' + 1) - k := by
    have hinj : Function.Injective (mulLeftRightLin (1 : Matrix (Fin m) (Fin m) ℂ) Q) := by
      intro X Y hXY
      simp only [mulLeftRightLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mul] at hXY
      calc X = (X * Q) * Q⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.mul_one]
        _ = (Y * Q) * Q⁻¹ := by rw [hXY]
        _ = Y := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.mul_one]
    have h1 := LinearMap.finrank_range_of_inj
      (f := (mulLeftRightLin (1 : Matrix (Fin m) (Fin m) ℂ) Q).comp W₁.subtype)
      (hinj.comp Subtype.val_injective)
    have hr : LinearMap.range ((mulLeftRightLin (1 : Matrix (Fin m) (Fin m) ℂ) Q).comp W₁.subtype) = W₂ := by
      ext X; simp [W₂]
    rw [hr] at h1
    rw [h1, hW₁_dim]
  -- Define S i = (vecMulVec (e_i) (v i)) * Q = vecMulVec (e_i) (Qᵀ *ᵥ v i) ∈ W₂
  let w : Fin m → Fin (n' + 1) → ℂ := fun i => Qᵀ.mulVec (v i)
  have hS_mem : ∀ i : Fin m, Matrix.vecMulVec (Pi.single i 1) (w i) ∈ W₂ := by
    intro i
    refine ⟨Matrix.vecMulVec (Pi.single i 1) (v i), hv_mem i, ?_⟩
    simp only [mulLeftRightLin, LinearMap.coe_mk, AddHom.coe_mk, mulLeftRight_vecMulVec,
      Matrix.one_mulVec, w]
  have hw_last : ∀ i : Fin m, w i (Fin.last n') ≠ 0 := by
    intro i
    have heq : w i (Fin.last n') = ∑ j : Fin (n' + 1), v i j * y j := by
      simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQ_last]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [heq]
    exact hy i
  -- Last-column linear map on W₂ is surjective onto Fin m → ℂ
  let lastCol : Matrix (Fin m) (Fin (n' + 1)) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun X i => X i (Fin.last n')
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let lastColW₂ : W₂ →ₗ[ℂ] (Fin m → ℂ) := lastCol.comp W₂.subtype
  have hsurj : Function.Surjective lastColW₂ := by
    intro z
    let X : Matrix (Fin m) (Fin (n' + 1)) ℂ :=
      ∑ i : Fin m, (z i / w i (Fin.last n')) • Matrix.vecMulVec (Pi.single i 1) (w i)
    have hX : X ∈ W₂ := W₂.sum_mem fun i _ => W₂.smul_mem _ (hS_mem i)
    refine ⟨⟨X, hX⟩, ?_⟩
    ext a
    change X a (Fin.last n') = z a
    simp only [X, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [div_mul_cancel₀ _ (hw_last a)]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Kernel K = W₂ ∩ ker(lastCol) has finrank = m * n' - k
  let K : Submodule ℂ (Matrix (Fin m) (Fin (n' + 1)) ℂ) := W₂ ⊓ LinearMap.ker lastCol
  have hK_dim : Module.finrank ℂ K = m * n' - k := by
    have h := LinearMap.finrank_range_add_finrank_ker lastColW₂
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hW₂_dim] at h
    have hker_eq : Module.finrank ℂ (LinearMap.ker lastColW₂) = Module.finrank ℂ K := by
      let e : LinearMap.ker lastColW₂ ≃ₗ[ℂ] K :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [hker_eq] at h
    have : m * (n' + 1) = m * n' + m := by ring
    omega
  -- Project K to M_{m×n'} by dropping the last column
  let dropCol : Matrix (Fin m) (Fin (n' + 1)) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n') ℂ :=
    { toFun := fun X i j => X i j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W' : Submodule ℂ (Matrix (Fin m) (Fin n') ℂ) := K.map dropCol
  have hW'_dim : Module.finrank ℂ W' ≤ m * n' - k := by
    calc Module.finrank ℂ W' ≤ Module.finrank ℂ K := Submodule.finrank_map_le _ _
      _ = m * n' - k := hK_dim
  -- Apply IH to W'
  obtain ⟨u', v', huv'⟩ := hIH W' hW'_dim
  -- Combine m rank-1 matrices S i with r' lifted rank-1 matrices (u' t) ⬝ (v_ext t)ᵀ
  let v_ext : Fin r' → Fin (n' + 1) → ℂ := fun t => Fin.snoc (v' t) 0
  let e : Fin (m + r') ≃ Fin m ⊕ Fin r' := finSumFinEquiv.symm
  let U : Fin (m + r') → Fin m → ℂ := fun t =>
    match e t with
    | Sum.inl i => Pi.single i 1
    | Sum.inr s => u' s
  let V : Fin (m + r') → Fin (n' + 1) → ℂ := fun t =>
    match e t with
    | Sum.inl i => w i
    | Sum.inr s => v_ext s
  refine ⟨U, V, ?_⟩
  let sp := Submodule.span ℂ (Set.range fun t => Matrix.vecMulVec (U t) (V t))
  have hS_in : ∀ i : Fin m, Matrix.vecMulVec (Pi.single i 1) (w i) ∈ sp := by
    intro i
    refine Submodule.subset_span ⟨e.symm (Sum.inl i), ?_⟩
    simp [U, V]
  have hR_in : ∀ s : Fin r', Matrix.vecMulVec (u' s) (v_ext s) ∈ sp := by
    intro s
    refine Submodule.subset_span ⟨e.symm (Sum.inr s), ?_⟩
    simp [U, V]
  intro X hX
  let Y : Matrix (Fin m) (Fin (n' + 1)) ℂ :=
    X - ∑ i : Fin m, (X i (Fin.last n') / w i (Fin.last n')) • Matrix.vecMulVec (Pi.single i 1) (w i)
  have hY_K : Y ∈ K := by
    refine ⟨W₂.sub_mem hX (W₂.sum_mem fun i _ => W₂.smul_mem _ (hS_mem i)), ?_⟩
    ext a
    change Y a (Fin.last n') = 0
    simp only [Y, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [div_mul_cancel₀ _ (hw_last a)]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdrop : dropCol Y ∈ W' := ⟨Y, hY_K, rfl⟩
  have hmem' := huv' hdrop
  rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem'
  rcases hmem' with ⟨c, hc⟩
  have hY_eq : Y = ∑ s : Fin r', c s • Matrix.vecMulVec (u' s) (v_ext s) := by
    ext a b
    refine Fin.lastCases ?_ ?_ b
    · have hYlast : Y a (Fin.last n') = 0 := congr_fun hY_K.2 a
      rw [hYlast]
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, v_ext, Fin.snoc_last]
    · intro j
      have hj : (∑ s : Fin r', c s • Matrix.vecMulVec (u' s) (v' s)) a j = Y a j.castSucc :=
        congr_fun (congr_fun hc a) j
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, v_ext,
        Fin.snoc_castSucc] using hj.symm
  have hX_eq : X = Y + ∑ i : Fin m, (X i (Fin.last n') / w i (Fin.last n')) •
      Matrix.vecMulVec (Pi.single i 1) (w i) := by
    simp [Y]
  rw [hX_eq, hY_eq]
  exact sp.add_mem (sp.sum_mem fun s _ => sp.smul_mem _ (hR_in s))
    (sp.sum_mem fun i _ => sp.smul_mem _ (hS_in i))

/-- Full Atkinson–Stephens reduction from `(m, n)` (`k ≤ m`, `k ≤ n`, `1 ≤ k`) to `(k, k)`:
if every subspace of `M_{k×k}` of dimension `≤ k² - k` has rank `≤ r₀`, then every subspace
of `M_{m×n}` of dimension `≤ m * n - k` has rank `≤ m * n - k * k + r₀`. -/
lemma atkinson_stephens_reduction {m n k r₀ : ℕ} (hm : k ≤ m) (hn : k ≤ n) (hk : 1 ≤ k)
    (hbase : ∀ W₀ : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ),
      Module.finrank ℂ W₀ ≤ k * k - k → HasRankLe W₀ r₀)
    (W : Submodule ℂ (Matrix (Fin m) (Fin n) ℂ))
    (hW : Module.finrank ℂ W ≤ m * n - k) :
    HasRankLe W (m * n - k * k + r₀) := by
  -- Step 1: reduce rows from m down to k (via column reduction on M_{k × m'})
  have hrow_base : ∀ (s : ℕ) (U : Submodule ℂ (Matrix (Fin k) (Fin (k + s)) ℂ)),
      Module.finrank ℂ U ≤ k * (k + s) - k → HasRankLe U (k * (k + s) - k * k + r₀) := by
    intro s
    induction s with
    | zero =>
      intro U hU
      have h0 := hbase U (by simpa using hU)
      have heq : k * (k + 0) - k * k + r₀ = r₀ := by simp
      rwa [heq]
    | succ s ih =>
      intro U hU
      have hstep := atkinson_stephens_col_step hk (Nat.le_add_right k s) ih U hU
      have heq : k + (k * (k + s) - k * k + r₀) = k * (k + (s + 1)) - k * k + r₀ := by
        have hkk : k * k ≤ k * (k + s) := Nat.mul_le_mul_left k (Nat.le_add_right k s)
        have : k * (k + (s + 1)) = k * (k + s) + k := by ring
        omega
      rwa [heq] at hstep
  have hmk : ∀ (U : Submodule ℂ (Matrix (Fin m) (Fin k) ℂ)),
      Module.finrank ℂ U ≤ m * k - k → HasRankLe U (m * k - k * k + r₀) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
    intro U hU
    have hUT : Module.finrank ℂ (U.map transposeLin) ≤ k * (k + s) - k := by
      calc Module.finrank ℂ (U.map transposeLin) ≤ Module.finrank ℂ U := Submodule.finrank_map_le _ _
        _ ≤ (k + s) * k - k := hU
        _ = k * (k + s) - k := by rw [Nat.mul_comm]
    have hres := hrow_base s (U.map transposeLin) hUT
    have heq : k * (k + s) - k * k + r₀ = (k + s) * k - k * k + r₀ := by rw [Nat.mul_comm]
    rw [heq] at hres
    exact HasRankLe.of_transpose hres
  -- Step 2: reduce columns from n down to k
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero =>
    simpa using hmk W (by simpa using hW)
  | succ t ih =>
    have hstep := atkinson_stephens_col_step (by omega : 1 ≤ m) (Nat.le_add_right k t)
      (ih (Nat.le_add_right k t)) W hW
    have heq : m + (m * (k + t) - k * k + r₀) = m * (k + (t + 1)) - k * k + r₀ := by
      have hkk : k * k ≤ m * (k + t) := Nat.mul_le_mul hm (Nat.le_add_right k t)
      have : m * (k + (t + 1)) = m * (k + t) + m := by ring
      omega
    rwa [heq] at hstep

end AtkinsonStephens

/-! ## Part 5: Base Case `mrank(3, 3, 6) ≤ 7` -/

section Base3x3

open Matrix

/-- Orthogonal complement of two `3×3` matrices under `tracePairing`. -/
def perp2 (A B : Matrix (Fin 3) (Fin 3) ℂ) : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  LinearMap.ker (tracePairing A) ⊓ LinearMap.ker (tracePairing B)

lemma tracePairing_eq_trace {m n : ℕ} (A X : Matrix (Fin m) (Fin n) ℂ) :
    tracePairing A X = Matrix.trace (Aᵀ * X) := by
  simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma tracePairing_mulLeftRight_inv {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (A X : Matrix (Fin m) (Fin n) ℂ) :
    tracePairing (P * A * Q) (P⁻¹ᵀ * X * Q⁻¹ᵀ) = tracePairing A X := by
  rw [tracePairing_eq_trace, tracePairing_eq_trace]
  have hPinvT : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hP, Matrix.transpose_one]
  have hQinvT : Q⁻¹ᵀ * Qᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
  calc Matrix.trace ((P * A * Q)ᵀ * (P⁻¹ᵀ * X * Q⁻¹ᵀ))
      = Matrix.trace (Qᵀ * Aᵀ * Pᵀ * (P⁻¹ᵀ * X * Q⁻¹ᵀ)) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (Qᵀ * (Aᵀ * (Pᵀ * P⁻¹ᵀ) * X * Q⁻¹ᵀ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((Aᵀ * X * Q⁻¹ᵀ) * Qᵀ) := by
        rw [hPinvT, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = Matrix.trace (Aᵀ * X * (Q⁻¹ᵀ * Qᵀ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * X) := by rw [hQinvT, Matrix.mul_one]

lemma hasRankLe_perp2_of_equiv {A B P Q : Matrix (Fin 3) (Fin 3) ℂ} {r : ℕ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : HasRankLe (perp2 (P * A * Q) (P * B * Q)) r) :
    HasRankLe (perp2 A B) r := by
  have hmap : (perp2 A B).map (mulLeftRightLin P⁻¹ᵀ Q⁻¹ᵀ) ≤ perp2 (P * A * Q) (P * B * Q) := by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨?_, ?_⟩
    · change tracePairing (P * A * Q) (P⁻¹ᵀ * X * Q⁻¹ᵀ) = 0
      rw [tracePairing_mulLeftRight_inv P Q hP hQ]; exact hX.1
    · change tracePairing (P * B * Q) (P⁻¹ᵀ * X * Q⁻¹ᵀ) = 0
      rw [tracePairing_mulLeftRight_inv P Q hP hQ]; exact hX.2
  have hPinvT : IsUnit (P⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hP.ringInverse
  have hQinvT : IsUnit (Q⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hQ.ringInverse
  exact HasRankLe.of_mulLeftRight hPinvT hQinvT (h.mono hmap)

lemma hasRankLe_perp2_of_transpose {A B : Matrix (Fin 3) (Fin 3) ℂ} {r : ℕ}
    (h : HasRankLe (perp2 Aᵀ Bᵀ) r) : HasRankLe (perp2 A B) r := by
  have hmap : (perp2 A B).map transposeLin ≤ perp2 Aᵀ Bᵀ := by
    rintro _ ⟨X, hX, rfl⟩
    have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, tracePairing Mᵀ Xᵀ = tracePairing M X := by
      intro M
      simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    refine ⟨?_, ?_⟩
    · change tracePairing Aᵀ Xᵀ = 0; rw [htr]; exact hX.1
    · change tracePairing Bᵀ Xᵀ = 0; rw [htr]; exact hX.2
  exact HasRankLe.of_transpose (h.mono hmap)

lemma perp2_eq_of_span_eq {A B A' B' : Matrix (Fin 3) (Fin 3) ℂ}
    (hsp : Submodule.span ℂ ({A, B} : Set _) = Submodule.span ℂ ({A', B'} : Set _)) :
    perp2 A B = perp2 A' B' := by
  have hmem_pair : ∀ (M N C : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ),
      C ∈ Submodule.span ℂ ({M, N} : Set _) → X ∈ perp2 M N → tracePairing C X = 0 := by
    intro M N C X hC hX
    rw [Submodule.mem_span_pair] at hC
    rcases hC with ⟨a, b, rfl⟩
    have hadd : tracePairing (a • M + b • N) X = a * tracePairing M X + b * tracePairing N X := by
      simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hadd, hX.1, hX.2, mul_zero, mul_zero, add_zero]
  ext X
  constructor
  · intro hX
    refine ⟨hmem_pair A B A' X ?_ hX, hmem_pair A B B' X ?_ hX⟩
    · rw [hsp]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hsp]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro hX
    refine ⟨hmem_pair A' B' A X ?_ hX, hmem_pair A' B' B X ?_ hX⟩
    · rw [← hsp]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [← hsp]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Helper: build `HasRankLe W 7` from an explicit `Fin 7` list of `(u, v)` pairs. -/
lemma hasRankLe_seven_of_explicit {W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (u v : Fin 7 → Fin 3 → ℂ)
    (h : ∀ X ∈ W, ∃ c : Fin 7 → ℂ, X = ∑ t : Fin 7, c t • Matrix.vecMulVec (u t) (v t)) :
    HasRankLe W 7 := by
  refine ⟨u, v, fun X hX => ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun ℂ]
  rcases h X hX with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Normal Form 1 (Case A): `perp2` of two distinct matrix units `E_{i₁ j₁}` and `E_{i₂ j₂}`
is spanned by the remaining 7 matrix units. -/
lemma hasRankLe_perp2_two_singles (p₁ p₂ : Fin 3 × Fin 3) (hne : p₁ ≠ p₂) :
    HasRankLe (perp2 (Matrix.single p₁.1 p₁.2 1) (Matrix.single p₂.1 p₂.2 1)) 7 := by
  classical
  let S : Finset (Fin 3 × Fin 3) := (Finset.univ.erase p₁).erase p₂
  have hp2_mem : p₂ ∈ Finset.univ.erase p₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hS_card : S.card = 7 := by
    rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  let eS : Fin 7 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
  refine ⟨fun t => Pi.single (eS t).1.1 1, fun t => Pi.single (eS t).1.2 1, ?_⟩
  intro X hX
  have hX1 : X p₁.1 p₁.2 = 0 := by
    have h0 : tracePairing (Matrix.single p₁.1 p₁.2 1) X = 0 := hX.1
    simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [Finset.sum_eq_single p₁.1] at h0
    · rw [Finset.sum_eq_single p₁.2] at h0
      · simpa using h0
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX2 : X p₂.1 p₂.2 = 0 := by
    have h0 : tracePairing (Matrix.single p₂.1 p₂.2 1) X = 0 := hX.2
    simp only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [Finset.sum_eq_single p₂.1] at h0
    · rw [Finset.sum_eq_single p₂.2] at h0
      · simpa using h0
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX_eq : X = ∑ p ∈ S, X p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases h1 : (i, j) = p₁
    · rcases Prod.ext_iff.mp h1 with ⟨rfl, rfl⟩
      rw [hX1]; symm
      apply Finset.sum_eq_zero; intro p hp
      have hp1 : p ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have : ¬(p.1 = p₁.1 ∧ p.2 = p₁.2) := fun ⟨a, b⟩ => hp1 (Prod.ext a b)
      simp [this]
    · by_cases h2 : (i, j) = p₂
      · rcases Prod.ext_iff.mp h2 with ⟨rfl, rfl⟩
        rw [hX2]; symm
        apply Finset.sum_eq_zero; intro p hp
        have hp2 : p ≠ p₂ := (Finset.mem_erase.mp hp).1
        have : ¬(p.1 = p₂.1 ∧ p.2 = p₂.2) := fun ⟨a, b⟩ => hp2 (Prod.ext a b)
        simp [this]
      · rw [Finset.sum_eq_single (i, j)]
        · simp
        · intro p _ hne'
          have : ¬(p.1 = i ∧ p.2 = j) := fun ⟨a, b⟩ => hne' (Prod.ext a b)
          simp [this]
        · intro hnot
          exfalso; exact hnot (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩)
  rw [hX_eq]
  apply Submodule.sum_mem
  intro p hp
  apply Submodule.smul_mem
  rw [single_eq_vecMulVec]
  exact Submodule.subset_span ⟨eS.symm ⟨p, hp⟩, by simp⟩

/-- Normal Form 2 (Case B1.1): `A = I₃`, `B = diag(0, μ₁, μ₂)` with `μ₁ ≠ μ₂`. -/
lemma hasRankLe_perp2_diag3 {μ₁ μ₂ : ℂ} (hμ : μ₁ ≠ μ₂) :
    HasRankLe (perp2 (1 : Matrix (Fin 3) (Fin 3) ℂ) (Matrix.diagonal ![0, μ₁, μ₂])) 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![μ₁ - μ₂, μ₂, -μ₁],
      Pi.single 0 1, Pi.single 0 1, Pi.single 1 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, 1, 1],
      Pi.single 1 1, Pi.single 2 1, Pi.single 0 1, Pi.single 2 1, Pi.single 0 1, Pi.single 1 1]
  refine hasRankLe_seven_of_explicit u v fun X hX => ?_
  have h1 : X 0 0 + X 1 1 + X 2 2 = 0 := by
    have h0 : tracePairing (1 : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.1
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have h2 : μ₁ * X 1 1 + μ₂ * X 2 2 = 0 := by
    have h0 : tracePairing (Matrix.diagonal ![0, μ₁, μ₂]) X = 0 := hX.2
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have hne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
  let α : ℂ := X 0 0 / (μ₁ - μ₂)
  refine ⟨![α, X 0 1 - α * (μ₁ - μ₂), X 0 2 - α * (μ₁ - μ₂),
             X 1 0 - α * μ₂, X 1 2 - α * μ₂,
             X 2 0 + α * μ₁, X 2 1 + α * μ₁], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, u, v]
  · simp only [α]; field_simp [hne]
  · simp only [α]; field_simp [hne]; linear_combination -μ₂ * h1 + h2
  · simp only [α]; field_simp [hne]; linear_combination μ₁ * h1 - h2

/-- Normal Form 3 (Case B1.2): `A = I₃`, `B = !![0, 1, 0; 0, 0, 0; 0, 0, 1]`. -/
lemma hasRankLe_perp2_jordan21 :
    HasRankLe (perp2 (1 : Matrix (Fin 3) (Fin 3) ℂ) !![0, 1, 0; 0, 0, 0; 0, 0, 1]) 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 1], ![1, 1, 1],
      Pi.single 0 1, Pi.single 1 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, 1, -1], ![0, 1, -1],
      Pi.single 2 1, Pi.single 0 1, Pi.single 2 1, Pi.single 0 1, Pi.single 1 1]
  refine hasRankLe_seven_of_explicit u v fun X hX => ?_
  have h1 : X 0 0 + X 1 1 + X 2 2 = 0 := by
    have h0 : tracePairing (1 : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.1
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have h2 : X 0 1 + X 2 2 = 0 := by
    have h0 : tracePairing (!![0, 1, 0; 0, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.2
    simpa [tracePairing, Fin.sum_univ_three] using h0
  let a := X 0 1
  let b := X 1 1
  refine ⟨![a - b, b, X 0 2 + a, X 1 0, X 1 2 + b, X 2 0 - (a - b), X 2 1 - a], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, u, v, a, b]
  · linear_combination h1 - h2
  · ring
  · ring
  · linear_combination h2

/-- Normal Form 4 (Case B1.3): `A = I₃`, `B = !![0, 1, 0; 0, 0, 1; 0, 0, 0]`. -/
lemma hasRankLe_perp2_jordan3 :
    HasRankLe (perp2 (1 : Matrix (Fin 3) (Fin 3) ℂ) !![0, 1, 0; 0, 0, 1; 0, 0, 0]) 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 0, 1], ![1, 1, 0], ![1, -1, 0],
      Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![-1, 0, 1], ![1, -1, 1], ![1, 1, 1],
      Pi.single 2 1, Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]
  refine hasRankLe_seven_of_explicit u v fun X hX => ?_
  have h1 : X 0 0 + X 1 1 + X 2 2 = 0 := by
    have h0 : tracePairing (1 : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.1
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have h2 : X 0 1 + X 1 2 = 0 := by
    have h0 : tracePairing (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.2
    simpa [tracePairing, Fin.sum_univ_three] using h0
  let c₁ := -(X 0 0 + X 1 1)
  let c₂ := (-X 1 1 - X 0 1) / 2
  let c₃ := (-X 1 1 + X 0 1) / 2
  refine ⟨![c₁, c₂, c₃,
             X 0 2 - c₁ - c₂ - c₃,
             X 1 0 - c₂ + c₃,
             X 2 0 + c₁,
             X 2 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, u, v, c₁, c₂, c₃]
  · ring
  · ring
  · ring
  · linear_combination h2
  · ring
  · linear_combination h1

/-- Normal Form 5 (Case B2.1): `A = diag(1, 1, 0)`, `B = !![0, 0, 0; 1, 0, 0; 0, 1, 0]`. -/
lemma hasRankLe_perp2_sing_chain :
    HasRankLe (perp2 !![1, 0, 0; 0, 1, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 1, 0]) 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 1, 1], ![1, -1, 1],
      Pi.single 0 1, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, -1, 0], ![1, 1, 0],
      Pi.single 1 1, Pi.single 2 1, Pi.single 2 1, Pi.single 0 1, Pi.single 2 1]
  refine hasRankLe_seven_of_explicit u v fun X hX => ?_
  have h1 : X 0 0 + X 1 1 = 0 := by
    have h0 : tracePairing (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.1
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have h2 : X 1 0 + X 2 1 = 0 := by
    have h0 : tracePairing (!![0, 0, 0; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.2
    simpa [tracePairing, Fin.sum_univ_three] using h0
  let c₁ := (X 0 0 + X 1 0) / 2
  let c₂ := (X 0 0 - X 1 0) / 2
  refine ⟨![c₁, c₂, X 0 1 + c₁ - c₂, X 0 2, X 1 2, X 2 0 - c₁ - c₂, X 2 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, u, v, c₁, c₂]
  · ring
  · ring
  · linear_combination h1
  · linear_combination h2

/-- Normal Form 6 (Case B2.3): `A = diag(1, 1, 0)`, `B = !![0, 0, 1; 0, 0, 0; 0, 1, 0]`. -/
lemma hasRankLe_perp2_sing_cross :
    HasRankLe (perp2 !![1, 0, 0; 0, 1, 0; 0, 0, 0] !![0, 0, 1; 0, 0, 0; 0, 1, 0]) 7 := by
  let u : Fin 7 → Fin 3 → ℂ :=
    ![![1, 1, 0], ![1, 0, 1],
      Pi.single 0 1, Pi.single 1 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1]
  let v : Fin 7 → Fin 3 → ℂ :=
    ![![1, -1, 0], ![0, -1, 1],
      Pi.single 1 1, Pi.single 0 1, Pi.single 2 1, Pi.single 0 1, Pi.single 2 1]
  refine hasRankLe_seven_of_explicit u v fun X hX => ?_
  have h1 : X 0 0 + X 1 1 = 0 := by
    have h0 : tracePairing (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.1
    simpa [tracePairing, Fin.sum_univ_three] using h0
  have h2 : X 0 2 + X 2 1 = 0 := by
    have h0 : tracePairing (!![0, 0, 1; 0, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) X = 0 := hX.2
    simpa [tracePairing, Fin.sum_univ_three] using h0
  refine ⟨![X 0 0, X 0 2, X 0 1 + X 0 0 + X 0 2, X 1 0 - X 0 0, X 1 2, X 2 0, X 2 2 - X 0 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Fin.sum_univ_succ, u, v]
  · linear_combination h1
  · linear_combination h2

/-! ### Part 5b: Classification of `3×3` matrix pencils and `base_3x3_six_hasRankLe_seven` -/

/-- A `3×3` matrix is rank-1 if it is nonzero and an outer product `u vᵀ`. -/
def IsRank1 (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M ≠ 0 ∧ ∃ u v : Fin 3 → ℂ, M = Matrix.vecMulVec u v

lemma isRank1_iff_mulLeftRight {M P Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsRank1 (P * M * Q) ↔ IsRank1 M := by
  constructor
  · rintro ⟨hne, u, v, h⟩
    refine ⟨?_, P⁻¹.mulVec u, (Q⁻¹)ᵀ.mulVec v, ?_⟩
    · intro hM; apply hne; simp [hM]
    · have h1 : M = P⁻¹ * (P * M * Q) * Q⁻¹ := by
        calc M = (P⁻¹ * P) * M * (Q * Q⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
                Matrix.one_mul, Matrix.mul_one]
          _ = P⁻¹ * (P * M * Q) * Q⁻¹ := by simp [Matrix.mul_assoc]
      rw [h1, h, mulLeftRight_vecMulVec]
  · rintro ⟨hne, u, v, rfl⟩
    refine ⟨?_, P.mulVec u, Qᵀ.mulVec v, mulLeftRight_vecMulVec P Q u v⟩
    intro h0
    apply hne
    calc Matrix.vecMulVec u v = P⁻¹ * (P * Matrix.vecMulVec u v * Q) * Q⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one,
            ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
      _ = 0 := by rw [h0]; simp

lemma isRank1_iff_transpose {M : Matrix (Fin 3) (Fin 3) ℂ} :
    IsRank1 Mᵀ ↔ IsRank1 M := by
  constructor
  · rintro ⟨hne, u, v, h⟩
    refine ⟨fun h0 => hne (by simp [h0]), v, u, ?_⟩
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_vecMulVec] using this
  · rintro ⟨hne, u, v, rfl⟩
    exact ⟨fun h0 => hne (by have := congrArg Matrix.transpose h0; simpa using this),
      v, u, Matrix.transpose_vecMulVec u v⟩

lemma isUnit_det_of_cols_li (v : Fin 3 → Fin 3 → ℂ) (hli : LinearIndependent ℂ v) :
    IsUnit (Matrix.of (fun i j => v j i)).det := by
  set P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j => v j i)
  have hinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have h0 : ∑ j : Fin 3, c j • v j = 0 := by
      ext i
      have hi : P.mulVec c i = 0 := congrFun hc i
      simpa [P, Matrix.mulVec, dotProduct, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hli c h0)
  have hsurj : Function.Surjective P.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective P.mulVecLin ⟨hinj, hsurj⟩
  let Q : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hQP : Q * P = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
      LinearMap.id_apply]
    exact e.symm_apply_apply x
  rw [isUnit_iff_ne_zero]
  intro h0
  have h1 : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

lemma extend_two_vecs (v₀ v₁ : Fin 3 → ℂ) (hli : LinearIndependent ℂ ![v₀, v₁]) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ,
      IsUnit P.det ∧ (fun i => P i 0) = v₀ ∧ (fun i => P i 1) = v₁ := by
  let S : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ (Set.range ![v₀, v₁])
  have hlt : Module.finrank ℂ S < Module.finrank ℂ (Fin 3 → ℂ) := by
    have h1 : Module.finrank ℂ S ≤ 2 := finrank_span_range_le ![v₀, v₁]
    have h2 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    omega
  have hne : S ≠ ⊤ := by
    intro h; rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 3 → ℂ, v₂ ∉ S := by
    by_contra h; push Not at h; apply hne; exact eq_top_iff.mpr (fun x _ => h x)
  have hli3 : LinearIndependent ℂ ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hv₂
      have : v₂ = (-((c 2)⁻¹ * c 0)) • v₀ + (-((c 2)⁻¹ * c 1)) • v₁ := by
        have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
          simpa [Fin.sum_univ_three] using hc
        ext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [h2]
        linear_combination hi
      rw [this]
      refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    have hsum01 : ∑ j : Fin 2, (![c 0, c 1] j) • (![v₀, v₁] j) = 0 := by
      have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
        simpa [Fin.sum_univ_three] using hc
      simpa [Fin.sum_univ_two, hc2] using hsum
    have hc01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] hsum01
    intro j
    fin_cases j
    · exact hc01 0
    · exact hc01 1
    · exact hc2
  exact ⟨Matrix.of (fun i j => ![v₀, v₁, v₂] j i), isUnit_det_of_cols_li _ hli3, rfl, rfl⟩

lemma extend_one_vec (v₀ : Fin 3 → ℂ) (hv₀ : v₀ ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P.det ∧ (fun i => P i 0) = v₀ := by
  let S : Submodule ℂ (Fin 3 → ℂ) := ℂ ∙ v₀
  have hlt : Module.finrank ℂ S < Module.finrank ℂ (Fin 3 → ℂ) := by
    have h1 : Module.finrank ℂ S ≤ 1 := by
      have hS : S = Submodule.span ℂ (Set.range (fun _ : Fin 1 => v₀)) := by
        simp [S, Set.range_const]
      rw [hS]; exact finrank_span_range_le (fun _ : Fin 1 => v₀)
    have h2 : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
    omega
  have hne : S ≠ ⊤ := by
    intro h; rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 3 → ℂ, v₁ ∉ S := by
    by_contra h; push Not at h; apply hne; exact eq_top_iff.mpr (fun x _ => h x)
  have hli2 : LinearIndependent ℂ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v₀ + c 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hv₁
      rw [Submodule.mem_span_singleton]
      refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
      ext i
      have hi := congrFun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp [h1]
      linear_combination -hi
    have hc0 : c 0 = 0 := by
      have : c 0 • v₀ = 0 := by simpa [hc1] using hsum
      exact (smul_eq_zero.mp this).resolve_right hv₀
    intro j; fin_cases j <;> assumption
  obtain ⟨P, hP, h0, _⟩ := extend_two_vecs v₀ v₁ hli2
  exact ⟨P, hP, h0⟩

lemma inv_mulVec_col {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P.det) (j : Fin 3) :
    P⁻¹.mulVec (fun i => P i j) = Pi.single j 1 := by
  have h1 : P.mulVec (Pi.single j 1) = fun i => P i j := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]

/-- Case A: `perp2` of two linearly independent rank-1 matrices has rank `≤ 7`. -/
lemma hasRankLe_perp2_of_two_rank1 {u₁ v₁ u₂ v₂ : Fin 3 → ℂ}
    (hli : LinearIndependent ℂ ![Matrix.vecMulVec u₁ v₁, Matrix.vecMulVec u₂ v₂]) :
    HasRankLe (perp2 (Matrix.vecMulVec u₁ v₁) (Matrix.vecMulVec u₂ v₂)) 7 := by
  have hR1 : Matrix.vecMulVec u₁ v₁ ≠ 0 := hli.ne_zero 0
  have hR2 : Matrix.vecMulVec u₂ v₂ ≠ 0 := hli.ne_zero 1
  have hu1 : u₁ ≠ 0 := fun h => hR1 (by simp [h])
  have hv1 : v₁ ≠ 0 := fun h => hR1 (by simp [h])
  have hu2 : u₂ ≠ 0 := fun h => hR2 (by simp [h])
  have hv2 : v₂ ≠ 0 := fun h => hR2 (by simp [h])
  by_cases hliu : LinearIndependent ℂ ![u₁, u₂]
  · obtain ⟨P, hP, hP0, hP1⟩ := extend_two_vecs u₁ u₂ hliu
    have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
    by_cases hliv : LinearIndependent ℂ ![v₁, v₂]
    · obtain ⟨Q, hQ, hQ0, hQ1⟩ := extend_two_vecs v₁ v₂ hliv
      have hQinvT : IsUnit Q⁻¹ᵀ.det := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hQ.ringInverse
      apply hasRankLe_perp2_of_equiv hPinv hQinvT
      have hA : P⁻¹ * Matrix.vecMulVec u₁ v₁ * Q⁻¹ᵀ = Matrix.single 0 0 1 := by
        rw [mulLeftRight_vecMulVec, Matrix.transpose_transpose, ← hP0, ← hQ0,
          inv_mulVec_col hP 0, inv_mulVec_col hQ 0, ← single_eq_vecMulVec]
      have hB : P⁻¹ * Matrix.vecMulVec u₂ v₂ * Q⁻¹ᵀ = Matrix.single 1 1 1 := by
        rw [mulLeftRight_vecMulVec, Matrix.transpose_transpose, ← hP1, ← hQ1,
          inv_mulVec_col hP 1, inv_mulVec_col hQ 1, ← single_eq_vecMulVec]
      rw [hA, hB]
      exact hasRankLe_perp2_two_singles (0, 0) (1, 1) (by decide)
    · -- `v₁, v₂` are linearly dependent, so `v₂ = d • v₁` with `d ≠ 0`
      obtain ⟨d, hd, hvd⟩ : ∃ d : ℂ, d ≠ 0 ∧ v₂ = d • v₁ := by
        rw [Fintype.linearIndependent_iff] at hliv
        push Not at hliv
        obtain ⟨c, hc, j, hcj⟩ := hliv
        have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 ≠ 0 := by
          intro h1
          have hc0 : c 0 = 0 := ((smul_eq_zero.mp (by simpa [h1] using hsum)).resolve_right hv1)
          fin_cases j <;> exact hcj (by assumption)
        refine ⟨-(c 1)⁻¹ * c 0, ?_, ?_⟩
        · intro h0
          have hc0 : c 0 = 0 := by
            have : (c 1)⁻¹ * c 0 = 0 := by linear_combination -h0
            exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hc1)
          exact hv2 ((smul_eq_zero.mp (by simpa [hc0] using hsum)).resolve_left hc1)
        · ext i
          have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          field_simp [hc1]
          linear_combination hi
      obtain ⟨Q, hQ, hQ0⟩ := extend_one_vec v₁ hv1
      have hQinvT : IsUnit Q⁻¹ᵀ.det := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hQ.ringInverse
      apply hasRankLe_perp2_of_equiv hPinv hQinvT
      have hA : P⁻¹ * Matrix.vecMulVec u₁ v₁ * Q⁻¹ᵀ = Matrix.single 0 0 1 := by
        rw [mulLeftRight_vecMulVec, Matrix.transpose_transpose, ← hP0, ← hQ0,
          inv_mulVec_col hP 0, inv_mulVec_col hQ 0, ← single_eq_vecMulVec]
      have hB : P⁻¹ * Matrix.vecMulVec u₂ v₂ * Q⁻¹ᵀ = d • Matrix.single 1 0 1 := by
        rw [hvd, mulLeftRight_vecMulVec, Matrix.transpose_transpose, Matrix.mulVec_smul,
          ← hP1, ← hQ0, inv_mulVec_col hP 1, inv_mulVec_col hQ 0]
        ext i j; simp [Matrix.vecMulVec_apply, single_eq_vecMulVec]; ring
      rw [hA, hB]
      have hsp : Submodule.span ℂ ({Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ),
            d • Matrix.single 1 0 1} : Set _) =
          Submodule.span ℂ ({Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ),
            Matrix.single 1 0 1} : Set _) := by
        ext X; simp only [Submodule.mem_span_pair]
        constructor
        · rintro ⟨a, b, rfl⟩; exact ⟨a, b * d, by rw [smul_smul]⟩
        · rintro ⟨a, b, rfl⟩; exact ⟨a, b * d⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hd]⟩
      rw [perp2_eq_of_span_eq hsp]
      exact hasRankLe_perp2_two_singles (0, 0) (1, 0) (by decide)
  · -- `u₁, u₂` are linearly dependent, so `u₂ = c • u₁` with `c ≠ 0`, and `v₁, v₂` must be lin. indep.
    obtain ⟨c, hc, huc⟩ : ∃ c : ℂ, c ≠ 0 ∧ u₂ = c • u₁ := by
      rw [Fintype.linearIndependent_iff] at hliu
      push Not at hliu
      obtain ⟨k, hk, j, hkj⟩ := hliu
      have hsum : k 0 • u₁ + k 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hk
      have hk1 : k 1 ≠ 0 := by
        intro h1
        have hk0 : k 0 = 0 := ((smul_eq_zero.mp (by simpa [h1] using hsum)).resolve_right hu1)
        fin_cases j <;> exact hkj (by assumption)
      refine ⟨-(k 1)⁻¹ * k 0, ?_, ?_⟩
      · intro h0
        have hk0 : k 0 = 0 := by
          have : (k 1)⁻¹ * k 0 = 0 := by linear_combination -h0
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hk1)
        exact hu2 ((smul_eq_zero.mp (by simpa [hk0] using hsum)).resolve_left hk1)
      · ext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [hk1]
        linear_combination hi
    have hliv : LinearIndependent ℂ ![v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro k hk
      have hsum : k 0 • v₁ + k 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hk
      have hM : k 0 • Matrix.vecMulVec u₁ v₁ + (k 1 * c⁻¹) • Matrix.vecMulVec u₂ v₂ = 0 := by
        ext i j
        have hj := congrFun hsum j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, huc] at hj ⊢
        have : k 0 * (u₁ i * v₁ j) + k 1 * c⁻¹ * (c * u₁ i * v₂ j) =
            u₁ i * (k 0 * v₁ j + k 1 * v₂ j) := by
          field_simp [hc]
        rw [this, hj, mul_zero]
      have hM' : ∑ t : Fin 2, (![k 0, k 1 * c⁻¹] t) •
          (![Matrix.vecMulVec u₁ v₁, Matrix.vecMulVec u₂ v₂] t) = 0 := by
        simpa [Fin.sum_univ_two] using hM
      have h0 := Fintype.linearIndependent_iff.mp hli _ hM'
      intro j; fin_cases j
      · exact h0 0
      · have := h0 1; exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero hc)
    obtain ⟨P, hP, hP0⟩ := extend_one_vec u₁ hu1
    obtain ⟨Q, hQ, hQ0, hQ1⟩ := extend_two_vecs v₁ v₂ hliv
    have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
    have hQinvT : IsUnit Q⁻¹ᵀ.det := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv]; exact hQ.ringInverse
    apply hasRankLe_perp2_of_equiv hPinv hQinvT
    have hA : P⁻¹ * Matrix.vecMulVec u₁ v₁ * Q⁻¹ᵀ = Matrix.single 0 0 1 := by
      rw [mulLeftRight_vecMulVec, Matrix.transpose_transpose, ← hP0, ← hQ0,
        inv_mulVec_col hP 0, inv_mulVec_col hQ 0, ← single_eq_vecMulVec]
    have hB : P⁻¹ * Matrix.vecMulVec u₂ v₂ * Q⁻¹ᵀ = c • Matrix.single 0 1 1 := by
      rw [huc, mulLeftRight_vecMulVec, Matrix.transpose_transpose, Matrix.mulVec_smul,
        ← hP0, ← hQ1, inv_mulVec_col hP 0, inv_mulVec_col hQ 1]
      ext i j; simp [Matrix.vecMulVec_apply, single_eq_vecMulVec]; ring
    rw [hA, hB]
    have hsp : Submodule.span ℂ ({Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ),
          c • Matrix.single 0 1 1} : Set _) =
        Submodule.span ℂ ({Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ),
          Matrix.single 0 1 1} : Set _) := by
      ext X; simp only [Submodule.mem_span_pair]
      constructor
      · rintro ⟨a, b, rfl⟩; exact ⟨a, b * c, by rw [smul_smul]⟩
      · rintro ⟨a, b, rfl⟩; exact ⟨a, b * c⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hc]⟩
    rw [perp2_eq_of_span_eq hsp]
    exact hasRankLe_perp2_two_singles (0, 0) (0, 1) (by decide)

/-- Helper: a `3×3` matrix with `det = 0` has a nonzero vector in its right kernel. -/
lemma exists_mulVec_eq_zero_of_det_eq_zero {M : Matrix (Fin 3) (Fin 3) ℂ} (hdet : M.det = 0) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ M.mulVec v = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact h v hv0 hv
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  let Q : Matrix (Fin 3) (Fin 3) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hQM : Q * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_one,
      LinearMap.id_apply]
    exact e.symm_apply_apply x
  have h1 : Q.det * M.det = 1 := by rw [← Matrix.det_mul, hQM, Matrix.det_one]
  rw [hdet, mul_zero] at h1
  exact zero_ne_one h1

/-- Helper: quadratic roots over `ℂ`. -/
lemma exists_quadratic_roots (s p : ℂ) : ∃ μ₁ μ₂ : ℂ, μ₁ + μ₂ = s ∧ μ₁ * μ₂ = p := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * p) (by norm_num : 0 < 2)
  refine ⟨(s + δ) / 2, (s - δ) / 2, by ring, ?_⟩
  have hδ2 : δ ^ 2 = s ^ 2 - 4 * p := hδ
  linear_combination -hδ2 / 4

/-- Case B1: `perp2 1 B` when `span {1, B}` contains no rank-1 matrices and `1, B` are lin. indep. -/
lemma hasRankLe_perp2_of_one_no_rank1 {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hli : LinearIndependent ℂ ![(1 : Matrix (Fin 3) (Fin 3) ℂ), B])
    (hnorank1 : ∀ a b : ℂ, ¬ IsRank1 (a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B)) :
    HasRankLe (perp2 1 B) 7 := by
  -- Step 1: Pick an eigenvalue `lam₁` of `B` and shift `B₁ = B - lam₁ • 1`.
  have hdeg : B.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree B.charpoly_monic.ne_zero, B.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨lam₁, hlam₁⟩ := IsAlgClosed.exists_root B.charpoly hdeg
  let B₁ : Matrix (Fin 3) (Fin 3) ℂ := B - lam₁ • 1
  have hsp1 : Submodule.span ℂ ({(1 : Matrix (Fin 3) (Fin 3) ℂ), B} : Set _) =
      Submodule.span ℂ ({(1 : Matrix (Fin 3) (Fin 3) ℂ), B₁} : Set _) := by
    ext X; simp only [Submodule.mem_span_pair, B₁]
    constructor
    · rintro ⟨a, b, rfl⟩; refine ⟨a + b * lam₁, b, ?_⟩; module
    · rintro ⟨a, b, rfl⟩; refine ⟨a - b * lam₁, b, ?_⟩; module
  rw [perp2_eq_of_span_eq hsp1]
  have hB1_det : B₁.det = 0 := by
    have h0 : (Matrix.scalar (Fin 3) lam₁ - B).det = 0 := by
      simpa [Matrix.eval_charpoly] using hlam₁
    have hneg : B₁ = -(Matrix.scalar (Fin 3) lam₁ - B) := by
      ext i j; simp [B₁, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hneg, Matrix.det_neg, h0]; simp
  have hB1_ne : B₁ ≠ 0 := by
    intro h0
    have : (-lam₁) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : ℂ) • B = 0 := by
      have hsub : B - lam₁ • 1 = 0 := h0
      rw [← hsub]; module
    have hsum : ∑ t : Fin 2, (![-lam₁, 1] t) • (![(1 : Matrix (Fin 3) (Fin 3) ℂ), B] t) = 0 := by
      simpa [Fin.sum_univ_two] using this
    have := Fintype.linearIndependent_iff.mp hli _ hsum 1
    simp at this
  have hnorank1_B1 : ∀ a b : ℂ, ¬ IsRank1 (a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B₁) := by
    intro a b h
    have : a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B₁ = (a - b * lam₁) • 1 + b • B := by
      simp only [B₁]; module
    rw [this] at h; exact hnorank1 _ _ h
  -- Step 2: Conjugate `B₁` so column 0 is `0`.
  obtain ⟨w₀, hw₀, hB1w0⟩ := exists_mulVec_eq_zero_of_det_eq_zero hB1_det
  obtain ⟨P₀, hP₀, hP₀0⟩ := extend_one_vec w₀ hw₀
  have hP₀inv : IsUnit P₀⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP₀.ringInverse
  apply hasRankLe_perp2_of_equiv hP₀inv hP₀
  have hP1 : P₀⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * P₀ = 1 := by
    rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hP₀]
  rw [hP1]
  set B₂ : Matrix (Fin 3) (Fin 3) ℂ := P₀⁻¹ * B₁ * P₀
  have hB2_ne : B₂ ≠ 0 := by
    intro h0; apply hB1_ne
    calc B₁ = (P₀ * P₀⁻¹) * B₁ * (P₀ * P₀⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hP₀, Matrix.one_mul, Matrix.mul_one]
      _ = P₀ * B₂ * P₀⁻¹ := by simp [B₂, Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  have hnorank1_B2 : ∀ a b : ℂ, ¬ IsRank1 (a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B₂) := by
    intro a b h
    have heq : a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B₂ =
        P₀⁻¹ * (a • (1 : Matrix (Fin 3) (Fin 3) ℂ) + b • B₁) * P₀ := by
      simp [B₂, Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ hP₀]
    rw [heq, isRank1_iff_mulLeftRight hP₀inv hP₀] at h
    exact hnorank1_B1 a b h
  have hB2_col0 : ∀ i : Fin 3, B₂ i 0 = 0 := by
    have hmul : B₂.mulVec (Pi.single 0 1) = 0 := by
      simp only [B₂, ← Matrix.mulVec_mulVec]
      have hP0e : P₀.mulVec (Pi.single 0 1) = w₀ := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, ← hP₀0]
      rw [hP0e, hB1w0, Matrix.mulVec_zero]
    intro i
    have hi := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  -- Step 3: Factor the bottom-right 2×2 characteristic polynomial.
  let a := B₂ 0 1; let b := B₂ 0 2
  let c := B₂ 1 1; let d := B₂ 1 2
  let e := B₂ 2 1; let f := B₂ 2 2
  obtain ⟨μ₁, μ₂, hsum_μ, hprod_μ⟩ := exists_quadratic_roots (c + f) (c * f - d * e)
  have hdet_B2 : ∀ t : ℂ, (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₂).det =
      t * (t - μ₁) * (t - μ₂) := by
    intro t
    rw [Matrix.det_fin_three]
    simp [hB2_col0]
    linear_combination t * (t * hsum_μ - hprod_μ)
  -- Split into 3 eigenvalue subcases.
  by_cases hdist : μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧ μ₁ ≠ μ₂
  · -- Subcase B1a: 3 distinct eigenvalues `0, μ₁, μ₂`.
    rcases hdist with ⟨hμ1, hμ2, hμ12⟩
    obtain ⟨v₁, hv₁, hBv1⟩ := exists_mulVec_eq_zero_of_det_eq_zero (by
      rw [hdet_B2 μ₁]; ring)
    obtain ⟨v₂, hv₂, hBv2⟩ := exists_mulVec_eq_zero_of_det_eq_zero (by
      rw [hdet_B2 μ₂]; ring)
    have hB2v1 : B₂.mulVec v₁ = μ₁ • v₁ := by
      have : (μ₁ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec v₁ - B₂.mulVec v₁ = 0 := by
        simpa [Matrix.sub_mulVec] using hBv1
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this.symm
    have hB2v2 : B₂.mulVec v₂ = μ₂ • v₂ := by
      have : (μ₂ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec v₂ - B₂.mulVec v₂ = 0 := by
        simpa [Matrix.sub_mulVec] using hBv2
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this.symm
    let v₀ : Fin 3 → ℂ := Pi.single 0 1
    have hB2v0 : B₂.mulVec v₀ = 0 := by
      ext i; simp [v₀, Matrix.mulVec, dotProduct, Pi.single_apply, hB2_col0]
    have hli3 : LinearIndependent ℂ ![v₀, v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]
      intro k hk
      have h0 : k 0 • v₀ + k 1 • v₁ + k 2 • v₂ = 0 := by simpa [Fin.sum_univ_three] using hk
      have h1 : (k 1 * μ₁) • v₁ + (k 2 * μ₂) • v₂ = 0 := by
        have := congrArg B₂.mulVec h0
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hB2v0, hB2v1, hB2v2,
          smul_zero, zero_add, Matrix.mulVec_zero, smul_smul] at this
        exact this
      have h2 : (k 1 * μ₁ ^ 2) • v₁ + (k 2 * μ₂ ^ 2) • v₂ = 0 := by
        have := congrArg B₂.mulVec h1
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hB2v1, hB2v2,
          Matrix.mulVec_zero, smul_smul] at this
        simpa [sq, mul_assoc] using this
      have hk1 : k 1 = 0 := by
        have hcomb : (k 1 * μ₁ * (μ₁ - μ₂)) • v₁ = 0 := by
          ext i
          have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
          linear_combination hi2 - μ₂ * hi1
        have hcoeff := (smul_eq_zero.mp hcomb).resolve_right hv₁
        have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ12
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hsub)).resolve_right hμ1
      have hk2 : k 2 = 0 := by
        have : (k 2 * μ₂) • v₂ = 0 := by simpa [hk1] using h1
        exact (mul_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₂)).resolve_right hμ2
      have hk0 : k 0 = 0 := by
        have : k 0 • v₀ = 0 := by simpa [hk1, hk2] using h0
        have hv₀ : v₀ ≠ 0 := by intro h; simpa [v₀] using congrFun h 0
        exact (smul_eq_zero.mp this).resolve_right hv₀
      intro j; fin_cases j <;> assumption
    let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j => ![v₀, v₁, v₂] j i)
    have hP : IsUnit P.det := isUnit_det_of_cols_li _ hli3
    have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
    apply hasRankLe_perp2_of_equiv hPinv hP
    have hP1' : P⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * P = 1 := by
      rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hP]
    have hPB : P⁻¹ * B₂ * P = Matrix.diagonal ![0, μ₁, μ₂] := by
      have hmul : B₂ * P = P * Matrix.diagonal ![0, μ₁, μ₂] := by
        ext i j
        fin_cases j
        · have := congrFun hB2v0 i
          simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal] using this
        · have := congrFun hB2v1 i
          simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, mul_comm] using this
        · have := congrFun hB2v2 i
          simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, mul_comm] using this
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
    rw [hP1', hPB]
    exact hasRankLe_perp2_diag3 hμ12
  · by_cases hnilp : μ₁ = 0 ∧ μ₂ = 0
    · -- Subcase B1b: `μ₁ = 0 ∧ μ₂ = 0` (`B₂³ = 0`, `B₂² ≠ 0`).
      rcases hnilp with ⟨rfl, rfl⟩
      have hcf0 : c + f = 0 := by simpa using hsum_μ.symm
      have hdet0 : c * f - d * e = 0 := by simpa using hprod_μ.symm
      have hB2_cube : B₂ * B₂ * B₂ = 0 := by
        have hf : B₂ 2 2 = -B₂ 1 1 := by linear_combination hcf0
        have hde : B₂ 1 2 * B₂ 2 1 = -(B₂ 1 1 ^ 2) := by
          linear_combination -hdet0 + B₂ 1 1 * hf
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hB2_col0, hf]
        · linear_combination B₂ 0 1 * hde
        · linear_combination B₂ 0 2 * hde
        · linear_combination B₂ 1 1 * hde
        · linear_combination B₂ 1 2 * hde
        · linear_combination B₂ 2 1 * hde
        · linear_combination (-B₂ 1 1) * hde
      -- Show `B₂ * B₂ ≠ 0`, otherwise `B₂` is rank-1.
      have hB2_sq_ne : B₂ * B₂ ≠ 0 := by
        intro hsq
        have h01 : a * c + b * e = 0 := by
          have := congrFun (congrFun hsq 0) 1
          simpa [Matrix.mul_apply, Fin.sum_univ_three, hB2_col0, a, b, c, e] using this
        have h02 : a * d + b * f = 0 := by
          have := congrFun (congrFun hsq 0) 2
          simpa [Matrix.mul_apply, Fin.sum_univ_three, hB2_col0, a, b, d, f] using this
        apply hnorank1_B2 0 1
        rw [zero_smul, one_smul, zero_add]
        refine ⟨hB2_ne, ?_⟩
        by_cases hc0 : c ≠ 0
        · refine ⟨![a / c, 1, e / c], ![0, c, d], ?_⟩
          have hc0' : B₂ 1 1 ≠ 0 := hc0
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.vecMulVec_apply, hB2_col0, a, c, d, e]
          · field_simp [hc0']
          · rw [div_mul_eq_mul_div, eq_div_iff hc0']; linear_combination -(h02 - b * hcf0)
          · field_simp [hc0']
          · rw [div_mul_eq_mul_div, eq_div_iff hc0']; linear_combination hdet0
        · push Not at hc0
          have hf0 : f = 0 := by linear_combination hcf0 - hc0
          have hde0 : d * e = 0 := by linear_combination -hdet0 + f * hc0
          rcases mul_eq_zero.mp hde0 with hd0 | he0
          · by_cases he' : e = 0
            · refine ⟨Pi.single 0 1, ![0, a, b], ?_⟩
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.vecMulVec_apply, hB2_col0, a, b, c, d, e, f, hc0, hd0, he', hf0]
            · have hb0 : b = 0 := by
                have : b * e = 0 := by linear_combination h01 - a * hc0
                exact (mul_eq_zero.mp this).resolve_right he'
              refine ⟨![a, 0, e], ![0, 1, 0], ?_⟩
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.vecMulVec_apply, hB2_col0, a, b, c, d, e, f, hc0, hd0, hf0, hb0]
          · by_cases hd' : d = 0
            · refine ⟨Pi.single 0 1, ![0, a, b], ?_⟩
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.vecMulVec_apply, hB2_col0, a, b, c, d, e, f, hc0, hd', he0, hf0]
            · have ha0 : a = 0 := by
                have : a * d = 0 := by linear_combination h02 - b * hf0
                exact (mul_eq_zero.mp this).resolve_right hd'
              refine ⟨![b, d, 0], ![0, 0, 1], ?_⟩
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.vecMulVec_apply, hB2_col0, a, b, c, d, e, f, hc0, he0, hf0, ha0]
      -- Pick a cyclic basis `(B₂² v₃, B₂ v₃, v₃)`.
      obtain ⟨v₃, hv₃⟩ : ∃ v₃ : Fin 3 → ℂ, (B₂ * B₂).mulVec v₃ ≠ 0 := by
        by_contra h; push Not at h; apply hB2_sq_ne
        ext i j
        have := congrFun (h (Pi.single j 1)) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      let v₁ : Fin 3 → ℂ := (B₂ * B₂).mulVec v₃
      let v₂ : Fin 3 → ℂ := B₂.mulVec v₃
      have hBv1 : B₂.mulVec v₁ = 0 := by
        simp [v₁, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB2_cube]
      have hBv2 : B₂.mulVec v₂ = v₁ := by simp [v₁, v₂, Matrix.mulVec_mulVec]
      have hB2v2 : (B₂ * B₂).mulVec v₂ = 0 := by
        simp [v₂, Matrix.mulVec_mulVec, hB2_cube]
      have hB2v1 : (B₂ * B₂).mulVec v₁ = 0 := by
        rw [← Matrix.mulVec_mulVec, hBv1, Matrix.mulVec_zero]
      have hli3 : LinearIndependent ℂ ![v₁, v₂, v₃] := by
        rw [Fintype.linearIndependent_iff]
        intro k hk
        have h0 : k 0 • v₁ + k 1 • v₂ + k 2 • v₃ = 0 := by simpa [Fin.sum_univ_three] using hk
        have hk2 : k 2 = 0 := by
          have := congrArg (B₂ * B₂).mulVec h0
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hB2v1, hB2v2,
            smul_zero, zero_add, Matrix.mulVec_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hv₃
        have hk1 : k 1 = 0 := by
          have := congrArg B₂.mulVec (by simpa [hk2] using h0 : k 0 • v₁ + k 1 • v₂ = 0)
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBv1, hBv2,
            smul_zero, zero_add, Matrix.mulVec_zero] at this
          exact (smul_eq_zero.mp this).resolve_right hv₃
        have hk0 : k 0 = 0 := by
          have : k 0 • v₁ = 0 := by simpa [hk1, hk2] using h0
          exact (smul_eq_zero.mp this).resolve_right hv₃
        intro j; fin_cases j <;> assumption
      let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j => ![v₁, v₂, v₃] j i)
      have hP : IsUnit P.det := isUnit_det_of_cols_li _ hli3
      have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
      apply hasRankLe_perp2_of_equiv hPinv hP
      have hP1' : P⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * P = 1 := by
        rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hP]
      have hPB : P⁻¹ * B₂ * P = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
        have hmul : B₂ * P = P * !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
          ext i j; fin_cases j
          · have := congrFun hBv1 i
            simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
          · have := congrFun hBv2 i
            simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
          · change (B₂.mulVec v₃) i = _
            simp [P, v₂, Matrix.mul_apply, Fin.sum_univ_three]
        rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
      rw [hP1', hPB]
      exact hasRankLe_perp2_jordan3
    · -- Subcase B1c: 2 distinct eigenvalues (one repeated `lam_rep`, one simple `lam_simp`).
      obtain ⟨lam_rep, lam_simp, hlam_ne, hdet_fac⟩ :
          ∃ lam_rep lam_simp : ℂ, lam_simp ≠ lam_rep ∧
            ∀ t : ℂ, (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₂).det =
              (t - lam_rep) ^ 2 * (t - lam_simp) := by
        by_cases h1 : μ₁ = 0
        · have h2 : μ₂ ≠ 0 := fun h => hnilp ⟨h1, h⟩
          exact ⟨0, μ₂, h2, fun t => by rw [hdet_B2 t, h1]; ring⟩
        · by_cases h2 : μ₂ = 0
          · exact ⟨0, μ₁, h1, fun t => by rw [hdet_B2 t, h2]; ring⟩
          · have h12 : μ₁ = μ₂ := by
              by_contra hne; exact hdist ⟨h1, h2, hne⟩
            exact ⟨μ₁, 0, Ne.symm h1, fun t => by rw [hdet_B2 t, h12]; ring⟩
      let μ : ℂ := lam_simp - lam_rep
      have hμ : μ ≠ 0 := sub_ne_zero.mpr hlam_ne
      let B₃ : Matrix (Fin 3) (Fin 3) ℂ := μ⁻¹ • (B₂ - lam_rep • 1)
      have hsp3 : Submodule.span ℂ ({(1 : Matrix (Fin 3) (Fin 3) ℂ), B₂} : Set _) =
          Submodule.span ℂ ({(1 : Matrix (Fin 3) (Fin 3) ℂ), B₃} : Set _) := by
        ext X; simp only [Submodule.mem_span_pair, B₃]
        constructor
        · rintro ⟨x, y, rfl⟩
          refine ⟨x + y * lam_rep, y * μ, ?_⟩
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ hμ, mul_one]; module
        · rintro ⟨x, y, rfl⟩
          refine ⟨x - y * μ⁻¹ * lam_rep, y * μ⁻¹, ?_⟩
          module
      rw [perp2_eq_of_span_eq hsp3]
      have hnorank1_B3 : ∀ x y : ℂ, ¬ IsRank1 (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • B₃) := by
        intro x y h
        have : x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • B₃ =
            (x - y * μ⁻¹ * lam_rep) • 1 + (y * μ⁻¹) • B₂ := by simp only [B₃]; module
        rw [this] at h; exact hnorank1_B2 _ _ h
      have hdet_B3 : ∀ t : ℂ, (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₃).det =
          t ^ 2 * (t - 1) := by
        intro t
        have hmat : t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₃ =
            μ⁻¹ • ((lam_rep + μ * t) • 1 - B₂) := by
          simp only [B₃, smul_sub, smul_smul]
          ext i j; simp; field_simp [hμ]; ring
        rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet_fac (lam_rep + μ * t)]
        have : lam_rep + μ * t - lam_simp = μ * (t - 1) := by simp only [μ]; ring
        have h2 : lam_rep + μ * t - lam_rep = μ * t := by ring
        rw [this, h2]
        field_simp [hμ]
      -- Conjugate `B₃` so col 2 is an eigenvector for eigenvalue `1`.
      obtain ⟨u₃, hu₃, hB3u3⟩ := exists_mulVec_eq_zero_of_det_eq_zero (by rw [hdet_B3 1]; ring)
      have hB3u3' : B₃.mulVec u₃ = u₃ := by
        have : (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec u₃ - B₃.mulVec u₃ = 0 := by
          simpa [Matrix.sub_mulVec] using hB3u3
        rw [Matrix.one_mulVec, sub_eq_zero] at this; exact this.symm
      obtain ⟨Q₀, hQ₀, hQ₀0⟩ := extend_one_vec u₃ hu₃
      -- Swap columns 0 and 2 of Q₀ so u₃ is column 2.
      let S02 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
      have hS02 : IsUnit S02.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; norm_num [S02]
      let P₃ : Matrix (Fin 3) (Fin 3) ℂ := Q₀ * S02
      have hP₃ : IsUnit P₃.det := by rw [Matrix.det_mul]; exact hQ₀.mul hS02
      have hP₃inv : IsUnit P₃⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP₃.ringInverse
      apply hasRankLe_perp2_of_equiv hP₃inv hP₃
      have hP3_1 : P₃⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * P₃ = 1 := by
        rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hP₃]
      rw [hP3_1]
      set B₄ : Matrix (Fin 3) (Fin 3) ℂ := P₃⁻¹ * B₃ * P₃
      have hnorank1_B4 : ∀ x y : ℂ, ¬ IsRank1 (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • B₄) := by
        intro x y h
        have heq : x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • B₄ =
            P₃⁻¹ * (x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • B₃) * P₃ := by
          simp [B₄, Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul _ hP₃]
        rw [heq, isRank1_iff_mulLeftRight hP₃inv hP₃] at h
        exact hnorank1_B3 x y h
      have hB4_col2 : (fun i => B₄ i 2) = Pi.single 2 1 := by
        have hP3e : P₃.mulVec (Pi.single 2 1) = u₃ := by
          ext i; simp [P₃, S02, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, ← hQ₀0]
        have hmul : B₄.mulVec (Pi.single 2 1) = Pi.single 2 1 := by
          simp only [B₄, ← Matrix.mulVec_mulVec]
          rw [hP3e, hB3u3']
          calc P₃⁻¹.mulVec u₃ = P₃⁻¹.mulVec (P₃.mulVec (Pi.single 2 1)) := by rw [hP3e]
            _ = Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP₃, Matrix.one_mulVec]
        ext i
        have := congrFun hmul i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      have hdet_B4 : ∀ t : ℂ, (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₄).det =
          t ^ 2 * (t - 1) := by
        intro t
        have heq : t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₄ =
            P₃⁻¹ * (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₃) * P₃ := by
          simp [B₄, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hP₃]
        rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hdet_B3 t]
        have hinv : Ring.inverse P₃.det * P₃.det = 1 := Ring.inverse_mul_cancel _ hP₃
        linear_combination t ^ 2 * (t - 1) * hinv
      let p := B₄ 0 0; let q := B₄ 0 1; let r := B₄ 1 0; let s := B₄ 1 1
      have hB4_02 : B₄ 0 2 = 0 := by simpa using congrFun hB4_col2 0
      have hB4_12 : B₄ 1 2 = 0 := by simpa using congrFun hB4_col2 1
      have hB4_22 : B₄ 2 2 = 1 := by simpa using congrFun hB4_col2 2
      have hdet_poly : ∀ t : ℂ, (t - 1) * ((t - p) * (t - s) - q * r) = t ^ 2 * (t - 1) := by
        intro t
        have := hdet_B4 t
        rw [Matrix.det_fin_three] at this
        simp [hB4_02, hB4_12, hB4_22] at this
        linear_combination this
      have hps_sum : p + s = 0 := by
        have h2 := hdet_poly 2; have hm1 := hdet_poly (-1)
        linear_combination -(h2 + hm1 / 2) / 3
      have hps_det : p * s - q * r = 0 := by
        have h0 := hdet_poly 0
        linear_combination -h0
      -- Now `B₄² * (B₄ - 1) = 0`, and `B₄ * (B₄ - 1) ≠ 0`.
      have hB4_ann : B₄ * B₄ * (B₄ - 1) = 0 := by
        have hs : B₄ 1 1 = -B₄ 0 0 := by linear_combination hps_sum
        have hqr : B₄ 0 1 * B₄ 1 0 = -(B₄ 0 0 ^ 2) := by
          linear_combination -hps_det + B₄ 0 0 * hs
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hB4_02, hB4_12, hB4_22, hs]
        · linear_combination (B₄ 0 0 - 1) * hqr
        · linear_combination B₄ 0 1 * hqr
        · linear_combination B₄ 1 0 * hqr
        · linear_combination (-B₄ 0 0 - 1) * hqr
        · linear_combination B₄ 2 0 * hqr
        · linear_combination B₄ 2 1 * hqr
      have hB4_ne_proj : B₄ * (B₄ - 1) ≠ 0 := by
        intro hproj
        have hp0 : p = 0 := by
          have h00 : p * (p - 1) + q * r = 0 := by
            have := congrFun (congrFun hproj 0) 0
            simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three,
              hB4_02, hB4_12, hB4_22, p, q, r, s] using this
          have hs : s = -p := by linear_combination hps_sum
          linear_combination -h00 - hps_det + p * hs
        have hs0 : s = 0 := by linear_combination hps_sum - hp0
        have hq0 : q = 0 := by
          have h01 : p * q + q * (s - 1) = 0 := by
            have := congrFun (congrFun hproj 0) 1
            simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three,
              hB4_02, hB4_12, hB4_22, p, q, r, s] using this
          linear_combination -h01 + q * hp0 + q * hs0
        have hr0 : r = 0 := by
          have h10 : r * (p - 1) + s * r = 0 := by
            have := congrFun (congrFun hproj 1) 0
            simpa [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three,
              hB4_02, hB4_12, hB4_22, p, q, r, s] using this
          linear_combination -h10 + r * hp0 + r * hs0
        apply hnorank1_B4 0 1
        rw [zero_smul, one_smul, zero_add]
        refine ⟨fun h => by simpa [hB4_22] using congrFun (congrFun h 2) 2,
          Pi.single 2 1, ![B₄ 2 0, B₄ 2 1, 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMulVec_apply, hB4_02, hB4_12, hB4_22, hp0, hq0, hr0, hs0, p, q, r, s]
      -- Pick `w` with `v₁ = (B₄ * (B₄ - 1)) w ≠ 0`, `v₂ = (B₄ - 1) w`, `v₃ = e₂`.
      obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℂ, (B₄ * (B₄ - 1)).mulVec w ≠ 0 := by
        by_contra h; push Not at h; apply hB4_ne_proj
        ext i j
        have := congrFun (h (Pi.single j 1)) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
      let v₁ : Fin 3 → ℂ := (B₄ * (B₄ - 1)).mulVec w
      let v₂ : Fin 3 → ℂ := (B₄ - 1).mulVec w
      let v₃ : Fin 3 → ℂ := Pi.single 2 1
      have hBv1 : B₄.mulVec v₁ = 0 := by
        simp [v₁, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hB4_ann]
      have hBv2 : B₄.mulVec v₂ = v₁ := by simp [v₁, v₂, Matrix.mulVec_mulVec]
      have hBv3 : B₄.mulVec v₃ = v₃ := by
        ext i
        have hi := congrFun hB4_col2 i
        simpa [v₃, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      have hli3 : LinearIndependent ℂ ![v₁, v₂, v₃] := by
        rw [Fintype.linearIndependent_iff]
        intro k hk
        have h0 : k 0 • v₁ + k 1 • v₂ + k 2 • v₃ = 0 := by simpa [Fin.sum_univ_three] using hk
        have h1 : k 1 • v₁ + k 2 • v₃ = 0 := by
          have := congrArg B₄.mulVec h0
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hBv1, hBv2, hBv3] using this
        have hk2 : k 2 = 0 := by
          have := congrArg B₄.mulVec h1
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hBv1, hBv3, smul_zero, zero_add,
            Matrix.mulVec_zero] at this
          have hv₃ : v₃ ≠ 0 := by intro h; simpa [v₃] using congrFun h 2
          exact (smul_eq_zero.mp this).resolve_right hv₃
        have hk1 : k 1 = 0 := by
          have : k 1 • v₁ = 0 := by simpa [hk2] using h1
          exact (smul_eq_zero.mp this).resolve_right hw
        have hk0 : k 0 = 0 := by
          have : k 0 • v₁ = 0 := by simpa [hk1, hk2] using h0
          exact (smul_eq_zero.mp this).resolve_right hw
        intro j; fin_cases j <;> assumption
      let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j => ![v₁, v₂, v₃] j i)
      have hP : IsUnit P.det := isUnit_det_of_cols_li _ hli3
      have hPinv : IsUnit P⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
      apply hasRankLe_perp2_of_equiv hPinv hP
      have hP1' : P⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℂ) * P = 1 := by
        rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hP]
      have hPB : P⁻¹ * B₄ * P = !![0, 1, 0; 0, 0, 0; 0, 0, 1] := by
        have hmul : B₄ * P = P * !![0, 1, 0; 0, 0, 0; 0, 0, 1] := by
          ext i j; fin_cases j
          · have := congrFun hBv1 i
            simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
          · have := congrFun hBv2 i
            simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
          · have := congrFun hBv3 i
            simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
        rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
      rw [hP1', hPB]
      exact hasRankLe_perp2_jordan21

/-- Subcase B2.1 helper: `A₀ = diag(1, 1, 0)` and `B₀` has col 2 = 0, with `span {A₀, B₀}`
containing no rank-1 matrices and `A₀, B₀` linearly independent. -/
lemma hasRankLe_perp2_diag110_col2_zero {B₀ : Matrix (Fin 3) (Fin 3) ℂ}
    (hli : LinearIndependent ℂ ![(!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ), B₀])
    (hnorank1 : ∀ a b : ℂ,
      ¬ IsRank1 (a • (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) + b • B₀))
    (h02 : B₀ 0 2 = 0) (h12 : B₀ 1 2 = 0) (h22 : B₀ 2 2 = 0) :
    HasRankLe (perp2 !![1, 0, 0; 0, 1, 0; 0, 0, 0] B₀) 7 := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  -- First show `(B₀ 2 0, B₀ 2 1) ≠ (0, 0)`.
  have hrow2 : B₀ 2 0 ≠ 0 ∨ B₀ 2 1 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h20, h21⟩
    obtain ⟨lam, _, hsum_l, hprod_l⟩ :=
      exists_quadratic_roots (B₀ 0 0 + B₀ 1 1) (B₀ 0 0 * B₀ 1 1 - B₀ 0 1 * B₀ 1 0)
    have hquad : lam ^ 2 - (B₀ 0 0 + B₀ 1 1) * lam + (B₀ 0 0 * B₀ 1 1 - B₀ 0 1 * B₀ 1 0) = 0 := by
      linear_combination lam * hsum_l - hprod_l
    let M : Matrix (Fin 3) (Fin 3) ℂ := (-lam) • A₀ + (1 : ℂ) • B₀
    have hM_ne : M ≠ 0 := by
      intro h0
      have hsum : ∑ t : Fin 2, (![-lam, 1] t) • (![A₀, B₀] t) = 0 := by
        simpa [Fin.sum_univ_two, M] using h0
      have := Fintype.linearIndependent_iff.mp hli _ hsum 1
      simp at this
    have hM_det2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
      have : M 0 0 = B₀ 0 0 - lam := by simp [M, A₀]; ring
      have h11 : M 1 1 = B₀ 1 1 - lam := by simp [M, A₀]; ring
      have h01 : M 0 1 = B₀ 0 1 := by simp [M, A₀]
      have h10 : M 1 0 = B₀ 1 0 := by simp [M, A₀]
      rw [this, h11, h01, h10]
      linear_combination hquad
    have hM02 : M 0 2 = 0 := by simp [M, A₀, h02]
    have hM12 : M 1 2 = 0 := by simp [M, A₀, h12]
    have hM20 : M 2 0 = 0 := by simp [M, A₀, h20]
    have hM21 : M 2 1 = 0 := by simp [M, A₀, h21]
    have hM22 : M 2 2 = 0 := by simp [M, A₀, h22]
    apply hnorank1 (-lam) 1
    change IsRank1 M
    refine ⟨hM_ne, ?_⟩
    by_cases hp : M 0 0 ≠ 0
    · refine ⟨![1, M 1 0 / M 0 0, 0], ![M 0 0, M 0 1, 0], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec_apply, hM02, hM12, hM20, hM21, hM22]
      · field_simp [hp]
      · rw [div_mul_eq_mul_div, eq_div_iff hp]; linear_combination hM_det2
    · push Not at hp
      have hqr : M 0 1 * M 1 0 = 0 := by linear_combination -hM_det2 + M 1 1 * hp
      rcases mul_eq_zero.mp hqr with hq | hr
      · refine ⟨![0, 1, 0], ![M 1 0, M 1 1, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMulVec_apply, hp, hq, hM02, hM12, hM20, hM21, hM22]
      · refine ⟨![M 0 1, M 1 1, 0], ![0, 1, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMulVec_apply, hp, hr, hM02, hM12, hM20, hM21, hM22]
  -- Conjugate top-left 2×2 so row 2 becomes `(0, 1, 0)`.
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hA₁, hB1_02, hB1_12, hB1_20, hB1_21, hB1_22⟩ :
      ∃ P₁ Q₁ : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P₁.det ∧ IsUnit Q₁.det ∧
        P₁ * A₀ * Q₁ = A₀ ∧
        (P₁ * B₀ * Q₁) 0 2 = 0 ∧ (P₁ * B₀ * Q₁) 1 2 = 0 ∧
        (P₁ * B₀ * Q₁) 2 0 = 0 ∧ (P₁ * B₀ * Q₁) 2 1 = 1 ∧ (P₁ * B₀ * Q₁) 2 2 = 0 := by
    by_cases h21 : B₀ 2 1 ≠ 0
    · let P₁ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; B₀ 2 0, B₀ 2 1, 0; 0, 0, 1]
      let Q₁ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; -(B₀ 2 0 / B₀ 2 1), 1 / B₀ 2 1, 0; 0, 0, 1]
      have hP₁ : IsUnit P₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [P₁] using h21
      have hQ₁ : IsUnit Q₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
        simp [Q₁, h21]
      refine ⟨P₁, Q₁, hP₁, hQ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P₁, Q₁, A₀, Matrix.mul_apply, Fin.sum_univ_three]
        · field_simp [h21]; ring
        · field_simp [h21]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h02]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h02, h12]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        field_simp [h21]; ring
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        field_simp [h21]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]
    · push Not at h21
      have h20 : B₀ 2 0 ≠ 0 := hrow2.resolve_right (not_not.mpr h21)
      let P₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; B₀ 2 0, 0, 0; 0, 0, 1]
      let Q₁ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1 / B₀ 2 0, 0; 1, 0, 0; 0, 0, 1]
      have hP₁ : IsUnit P₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [P₁, h20]
      have hQ₁ : IsUnit Q₁.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [Q₁, h20]
      refine ⟨P₁, Q₁, hP₁, hQ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P₁, Q₁, A₀, Matrix.mul_apply, Fin.sum_univ_three]
        field_simp [h20]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h12]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h02]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h21]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        field_simp [h20]
      · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]
  apply hasRankLe_perp2_of_equiv hP₁ hQ₁
  change HasRankLe (perp2 (P₁ * A₀ * Q₁) (P₁ * B₀ * Q₁)) 7
  rw [hA₁]
  set B₁ : Matrix (Fin 3) (Fin 3) ℂ := P₁ * B₀ * Q₁
  have hnorank1_B1 : ∀ a b : ℂ, ¬ IsRank1 (a • A₀ + b • B₁) := by
    intro a b h
    have heq : a • A₀ + b • B₁ = P₁ * (a • A₀ + b • B₀) * Q₁ := by
      simp [B₁, Matrix.mul_add, Matrix.add_mul, hA₁]
    rw [heq, isRank1_iff_mulLeftRight hP₁ hQ₁] at h
    exact hnorank1 a b h
  -- Clear col 1 of rows 0, 1 using row 2.
  let P₂ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, -B₁ 0 1; 0, 1, -B₁ 1 1; 0, 0, 1]
  have hP₂ : IsUnit P₂.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; norm_num [P₂]
  have h1unit : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ).det := by simp
  apply hasRankLe_perp2_of_equiv hP₂ h1unit
  have hA₂ : P₂ * A₀ * 1 = A₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, A₀, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hA₂]
  set B₂ : Matrix (Fin 3) (Fin 3) ℂ := P₂ * B₁ * 1
  have hnorank1_B2 : ∀ a b : ℂ, ¬ IsRank1 (a • A₀ + b • B₂) := by
    intro a b h
    have heq : a • A₀ + b • B₂ = P₂ * (a • A₀ + b • B₁) * 1 := by
      have hP2A0 : P₂ * A₀ = A₀ := by simpa using hA₂
      simp [B₂, Matrix.mul_add, hP2A0]
    rw [heq, isRank1_iff_mulLeftRight hP₂ h1unit] at h
    exact hnorank1_B1 a b h
  have hB2_01 : B₂ 0 1 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
  have hB2_02 : B₂ 0 2 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_02, hB1_22]
  have hB2_11 : B₂ 1 1 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
  have hB2_12 : B₂ 1 2 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_12, hB1_22]
  have hB2_20 : B₂ 2 0 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_20]
  have hB2_21 : B₂ 2 1 = 1 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
  have hB2_22 : B₂ 2 2 = 0 := by
    simp [B₂, P₂, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_22]
  -- Shift `B₃ = B₂ - p • A₀` where `p = B₂ 0 0`.
  let p := B₂ 0 0
  let r := B₂ 1 0
  let B₃ : Matrix (Fin 3) (Fin 3) ℂ := (-p) • A₀ + (1 : ℂ) • B₂
  have hsp3 : Submodule.span ℂ ({A₀, B₂} : Set _) = Submodule.span ℂ ({A₀, B₃} : Set _) := by
    ext X; simp only [Submodule.mem_span_pair, B₃]
    constructor
    · rintro ⟨a, b, rfl⟩; refine ⟨a + b * p, b, ?_⟩; module
    · rintro ⟨a, b, rfl⟩; refine ⟨a - b * p, b, ?_⟩; module
  rw [perp2_eq_of_span_eq hsp3]
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hnorank1_B2 (-p) 1
    refine ⟨?_, ![0, -p, 1], ![0, 1, 0], ?_⟩
    · intro h0
      have := congrFun (congrFun h0 2) 1
      simp [A₀, hB2_21] at this
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecMulVec_apply, A₀, p, r, hB2_01, hB2_02, hB2_11, hB2_12,
          hB2_20, hB2_21, hB2_22, hr0]
  -- Transform `B₃` to `r • !![0, 0, 0; 1, 0, 0; 0, 1, 0]`.
  let P₃ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, p; 0, 0, r]
  have hP₃ : IsUnit P₃.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simpa [P₃] using hr_ne
  apply hasRankLe_perp2_of_equiv hP₃ h1unit
  have hA₃ : P₃ * A₀ * 1 = A₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₃, A₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hB₃ : P₃ * B₃ * 1 = r • !![0, 0, 0; 1, 0, 0; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₃, B₃, A₀, p, r, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        hB2_01, hB2_02, hB2_11, hB2_12, hB2_20, hB2_21, hB2_22]
  rw [hA₃, hB₃]
  have hsp4 : Submodule.span ℂ ({A₀, r • (!![0, 0, 0; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)} : Set _) =
      Submodule.span ℂ ({A₀, !![0, 0, 0; 1, 0, 0; 0, 1, 0]} : Set _) := by
    ext X; simp only [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b * r, by rw [smul_smul]⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨a, b * r⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ hr_ne]⟩
  rw [perp2_eq_of_span_eq hsp4]
  exact hasRankLe_perp2_sing_chain

/-- Case B2: `perp2 A B` when `A, B` are linearly independent, `span {A, B}` has no rank-1
matrices, and every matrix in `span {A, B}` is singular. -/
lemma hasRankLe_perp2_of_all_singular_no_rank1 {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hli : LinearIndependent ℂ ![A, B])
    (hnorank1 : ∀ a b : ℂ, ¬ IsRank1 (a • A + b • B))
    (hsing : ∀ a b : ℂ, (a • A + b • B).det = 0) :
    HasRankLe (perp2 A B) 7 := by
  have hA_ne : A ≠ 0 := hli.ne_zero 0
  have hA_det : A.det = 0 := by simpa using hsing 1 0
  obtain ⟨r, hrle, _, P, Q, hP, hQ, hPAQ⟩ := exists_equiv_diag_ones A
  have hr2 : r = 2 := by
    have hr0 : r ≠ 0 := by
      intro h0; apply hA_ne
      have hPAQ0 : P * A * Q = 0 := by
        ext i j; rw [hPAQ]; simp [h0]
      calc A = (P⁻¹ * P) * A * (Q * Q⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
              Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹ * (P * A * Q) * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPAQ0]; simp
    have hr1 : r ≠ 1 := by
      intro h1
      have hPAQ1 : P * A * Q = Matrix.single 0 0 1 := by
        ext i j; rw [hPAQ]; fin_cases i <;> fin_cases j <;> simp [h1]
      have hrank1 : IsRank1 (P * A * Q) := by
        rw [hPAQ1]
        refine ⟨by intro h0; simpa using congrFun (congrFun h0 0) 0,
          Pi.single 0 1, Pi.single 0 1, single_eq_vecMulVec 0 0⟩
      rw [isRank1_iff_mulLeftRight hP hQ] at hrank1
      exact hnorank1 1 0 (by simpa using hrank1)
    have hr3 : r ≠ 3 := by
      intro h3
      have hPAQ3 : P * A * Q = 1 := by
        ext i j; rw [hPAQ]; fin_cases i <;> fin_cases j <;> simp [h3]
      have hdet1 : (P * A * Q).det = 1 := by rw [hPAQ3, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, hA_det, mul_zero, zero_mul] at hdet1
      exact zero_ne_one hdet1
    omega
  let A₀ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  have hPAQ_eq : P * A * Q = A₀ := by
    ext i j; rw [hPAQ]; fin_cases i <;> fin_cases j <;> simp [A₀, hr2]
  apply hasRankLe_perp2_of_equiv hP hQ
  rw [hPAQ_eq]
  set B₀ : Matrix (Fin 3) (Fin 3) ℂ := P * B * Q
  have hli₀ : LinearIndependent ℂ ![A₀, B₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • A₀ + c 1 • B₀ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hAB : c 0 • A + c 1 • B = 0 := by
      have hM : P * (c 0 • A + c 1 • B) * Q = 0 := by
        simpa [B₀, hPAQ_eq, Matrix.mul_add, Matrix.add_mul] using hsum
      calc c 0 • A + c 1 • B = (P⁻¹ * P) * (c 0 • A + c 1 • B) * (Q * Q⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
              Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹ * (P * (c 0 • A + c 1 • B) * Q) * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hM]; simp
    exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hAB)
  have hnorank1₀ : ∀ a b : ℂ, ¬ IsRank1 (a • A₀ + b • B₀) := by
    intro a b h
    have heq : a • A₀ + b • B₀ = P * (a • A + b • B) * Q := by
      simp [B₀, hPAQ_eq, Matrix.mul_add, Matrix.add_mul]
    rw [heq, isRank1_iff_mulLeftRight hP hQ] at h
    exact hnorank1 a b h
  have hsing₀ : ∀ t : ℂ, (t • A₀ + B₀).det = 0 := by
    intro t
    have heq : t • A₀ + B₀ = P * (t • A + (1 : ℂ) • B) * Q := by
      simp [B₀, hPAQ_eq, Matrix.mul_add, Matrix.add_mul]
    rw [heq, Matrix.det_mul, Matrix.det_mul, hsing t 1, mul_zero, zero_mul]
  have hdet_eval : ∀ t : ℂ,
      B₀ 2 2 * t ^ 2 +
      (B₀ 2 2 * (B₀ 0 0 + B₀ 1 1) - (B₀ 0 2 * B₀ 2 0 + B₀ 1 2 * B₀ 2 1)) * t +
      B₀.det = 0 := by
    intro t
    have h0 := hsing₀ t
    rw [Matrix.det_fin_three] at h0 ⊢
    simp [A₀] at h0
    linear_combination h0
  have hB0_det : B₀.det = 0 := by simpa using hsing₀ 0
  have h22 : B₀ 2 2 = 0 := by
    have h1 := hdet_eval 1; have hm1 := hdet_eval (-1)
    linear_combination (h1 + hm1) / 2 - hB0_det
  have horth : B₀ 0 2 * B₀ 2 0 + B₀ 1 2 * B₀ 2 1 = 0 := by
    have h1 := hdet_eval 1
    linear_combination -h1 + (1 + B₀ 0 0 + B₀ 1 1) * h22 + hB0_det
  -- Split into B2.1 (`u = 0`), B2.2 (`v = 0`), and B2.3 (`u ≠ 0 ∧ v ≠ 0`).
  by_cases hu : B₀ 0 2 = 0 ∧ B₀ 1 2 = 0
  · exact hasRankLe_perp2_diag110_col2_zero hli₀ hnorank1₀ hu.1 hu.2 h22
  · by_cases hv : B₀ 2 0 = 0 ∧ B₀ 2 1 = 0
    · apply hasRankLe_perp2_of_transpose
      have hAT : A₀ᵀ = A₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
      rw [hAT]
      have hliT : LinearIndependent ℂ ![A₀, B₀ᵀ] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : c 0 • A₀ + c 1 • B₀ᵀ = 0 := by simpa [Fin.sum_univ_two] using hc
        have hsum' : c 0 • A₀ + c 1 • B₀ = 0 := by
          have := congrArg Matrix.transpose hsum
          simpa [hAT] using this
        exact Fintype.linearIndependent_iff.mp hli₀ c (by simpa [Fin.sum_univ_two] using hsum')
      have hnorank1T : ∀ a b : ℂ, ¬ IsRank1 (a • A₀ + b • B₀ᵀ) := by
        intro a b h
        have heq : a • A₀ + b • B₀ᵀ = (a • A₀ + b • B₀)ᵀ := by simp [hAT]
        rw [heq, isRank1_iff_transpose] at h
        exact hnorank1₀ a b h
      exact hasRankLe_perp2_diag110_col2_zero hliT hnorank1T hv.1 hv.2 h22
    · -- Subcase B2.3: both `(B₀ 0 2, B₀ 1 2)` and `(B₀ 2 0, B₀ 2 1)` are nonzero with dot product 0.
      obtain ⟨P₁, Q₁, hP₁, hQ₁, hA₁, hB1_02, hB1_12, hB1_20, hB1_21, hB1_22⟩ :
          ∃ P₁ Q₁ : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P₁.det ∧ IsUnit Q₁.det ∧
            P₁ * A₀ * Q₁ = A₀ ∧
            (P₁ * B₀ * Q₁) 0 2 = 1 ∧ (P₁ * B₀ * Q₁) 1 2 = 0 ∧
            (P₁ * B₀ * Q₁) 2 0 = 0 ∧ (P₁ * B₀ * Q₁) 2 1 = 1 ∧ (P₁ * B₀ * Q₁) 2 2 = 0 := by
        by_cases h20 : B₀ 2 0 ≠ 0
        · have h12_ne : B₀ 1 2 ≠ 0 := by
            intro h12
            have h02 : B₀ 0 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination horth - B₀ 2 1 * h12)).resolve_right h20
            exact hu ⟨h02, h12⟩
          let Q₁ : Matrix (Fin 3) (Fin 3) ℂ :=
            !![B₀ 0 2, 1 / B₀ 2 0, 0; B₀ 1 2, 0, 0; 0, 0, 1]
          let P₁ : Matrix (Fin 3) (Fin 3) ℂ :=
            !![0, 1 / B₀ 1 2, 0; B₀ 2 0, -(B₀ 0 2 * B₀ 2 0 / B₀ 1 2), 0; 0, 0, 1]
          have hQ₁ : IsUnit Q₁.det := by
            rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [Q₁, h12_ne, h20]
          have hP₁ : IsUnit P₁.det := by
            rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [P₁, h12_ne, h20]
          refine ⟨P₁, Q₁, hP₁, hQ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [P₁, Q₁, A₀, Matrix.mul_apply, Fin.sum_univ_three]
            · field_simp [h12_ne]
            · field_simp [h12_ne]; ring
            · field_simp [h20]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; field_simp [h12_ne]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; field_simp [h12_ne]; ring
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]
            linear_combination horth
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]; field_simp [h20]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]
        · push Not at h20
          have h21 : B₀ 2 1 ≠ 0 := fun h => hv ⟨h20, h⟩
          have h12 : B₀ 1 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination horth - B₀ 0 2 * h20)).resolve_right h21
          have h02_ne : B₀ 0 2 ≠ 0 := fun h => hu ⟨h, h12⟩
          let Q₁ : Matrix (Fin 3) (Fin 3) ℂ :=
            !![B₀ 0 2, 0, 0; 0, 1 / B₀ 2 1, 0; 0, 0, 1]
          let P₁ : Matrix (Fin 3) (Fin 3) ℂ :=
            !![1 / B₀ 0 2, 0, 0; 0, B₀ 2 1, 0; 0, 0, 1]
          have hQ₁ : IsUnit Q₁.det := by
            rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [Q₁, h02_ne, h21]
          have hP₁ : IsUnit P₁.det := by
            rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; simp [P₁, h02_ne, h21]
          refine ⟨P₁, Q₁, hP₁, hQ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [P₁, Q₁, A₀, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h02_ne, h21]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; field_simp [h02_ne]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h12]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h20, h22]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h20, h22]; field_simp [h21]
          · simp [P₁, Q₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h22]
      apply hasRankLe_perp2_of_equiv hP₁ hQ₁
      rw [hA₁]
      set B₁ : Matrix (Fin 3) (Fin 3) ℂ := P₁ * B₀ * Q₁
      have hB1_det : B₁.det = 0 := by
        simp [B₁, Matrix.det_mul, hB0_det]
      let P₂ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, -B₁ 0 1; 0, 1, -B₁ 1 1; 0, 0, 1]
      let Q₂ : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; -B₁ 0 0, 0, 1]
      have hP₂ : IsUnit P₂.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; norm_num [P₂]
      have hQ₂ : IsUnit Q₂.det := by rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; norm_num [Q₂]
      apply hasRankLe_perp2_of_equiv hP₂ hQ₂
      have hA₂ : P₂ * A₀ * Q₂ = A₀ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P₂, Q₂, A₀, Matrix.mul_apply, Fin.sum_univ_three]
      set B₂ : Matrix (Fin 3) (Fin 3) ℂ := P₂ * B₁ * Q₂
      have hB2_det : B₂.det = 0 := by simp [B₂, Matrix.det_mul, hB1_det]
      have hB2_10 : B₂ 1 0 = 0 := by
        have h00 : B₂ 0 0 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_02, hB1_20, hB1_22]
        have h01 : B₂ 0 1 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        have h02 : B₂ 0 2 = 1 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_02, hB1_22]
        have h11 : B₂ 1 1 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        have h12 : B₂ 1 2 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_12, hB1_22]
        have h20 : B₂ 2 0 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_20, hB1_22]
        have h21 : B₂ 2 1 = 1 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        have h22' : B₂ 2 2 = 0 := by
          simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_22]
        rw [Matrix.det_fin_three, h00, h01, h02, h11, h12, h20, h21, h22'] at hB2_det
        simpa using hB2_det
      have hB₂_eq : B₂ = !![0, 0, 1; 0, 0, 0; 0, 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_02, hB1_20, hB1_22]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_02, hB1_22]
        · exact hB2_10
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_12, hB1_22]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_20, hB1_22]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_21]
        · simp [B₂, P₂, Q₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hB1_22]
      rw [hA₂]
      change HasRankLe (perp2 A₀ B₂) 7
      rw [hB₂_eq]
      exact hasRankLe_perp2_sing_cross

/-- Base case (Atkinson–Stephens 1979): every subspace of `M_{3×3}(ℂ)` of dimension `≤ 6`
has tensor rank `≤ 7`. -/
lemma base_3x3_six_hasRankLe_seven (W : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hW : Module.finrank ℂ W ≤ 6) : HasRankLe W 7 := by
  let Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (W →ₗ[ℂ] ℂ) :=
    { toFun := fun A => (tracePairing A).comp W.subtype
      map_add' := fun A B => by
        ext ⟨X, _⟩; simp [tracePairing, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext ⟨X, _⟩; simp [tracePairing, Finset.mul_sum, mul_assoc] }
  let Z : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ) := LinearMap.ker Φ
  have hZ_dim : 3 ≤ Module.finrank ℂ Z := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    have hr : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ W := by
      calc Module.finrank ℂ (LinearMap.range Φ)
          ≤ Module.finrank ℂ (W →ₗ[ℂ] ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ W * Module.finrank ℂ ℂ := Module.finrank_linearMap ℂ ℂ W ℂ
        _ = Module.finrank ℂ W := by simp
    have htot : Module.finrank ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 9 := by
      rw [finrank_matrix_eq]
    rw [htot] at h
    change Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ Z = 9 at h
    omega
  have hW_le : ∀ A ∈ Z, ∀ B ∈ Z, W ≤ perp2 A B := by
    intro A hA B hB X hX
    refine ⟨?_, ?_⟩
    · change tracePairing A X = 0
      have := LinearMap.congr_fun hA ⟨X, hX⟩
      simpa [Φ] using this
    · change tracePairing B X = 0
      have := LinearMap.congr_fun hB ⟨X, hX⟩
      simpa [Φ] using this
  -- Case A: `Z` contains two linearly independent rank-1 matrices.
  by_cases hcaseA : ∃ R₁ ∈ Z, ∃ R₂ ∈ Z, IsRank1 R₁ ∧ IsRank1 R₂ ∧ LinearIndependent ℂ ![R₁, R₂]
  · rcases hcaseA with ⟨R₁, hR₁, R₂, hR₂, ⟨_, u₁, v₁, rfl⟩, ⟨_, u₂, v₂, rfl⟩, hli⟩
    exact (hasRankLe_perp2_of_two_rank1 hli).mono (hW_le _ hR₁ _ hR₂)
  · -- Case B: find two linearly independent `A, B ∈ Z` whose span contains NO rank-1 matrices.
    push Not at hcaseA
    obtain ⟨A, hA, B, hB, hli, hnorank1⟩ :
        ∃ A ∈ Z, ∃ B ∈ Z, LinearIndependent ℂ ![A, B] ∧
          ∀ a b : ℂ, ¬ IsRank1 (a • A + b • B) := by
      by_cases hex : ∃ R₀ ∈ Z, IsRank1 R₀
      · rcases hex with ⟨R₀, hR₀, hR₀_r1⟩
        have hR₀_ne : R₀ ≠ 0 := hR₀_r1.1
        have hall_in : ∀ M ∈ Z, IsRank1 M → M ∈ ℂ ∙ R₀ := by
          intro M hM hMr1
          have hdep := hcaseA R₀ hR₀ M hM hR₀_r1 hMr1
          rw [Fintype.linearIndependent_iff] at hdep
          push Not at hdep
          obtain ⟨c, hc, j, hcj⟩ := hdep
          have hsum : c 0 • R₀ + c 1 • M = 0 := by simpa [Fin.sum_univ_two] using hc
          have hc1 : c 1 ≠ 0 := by
            intro h1
            have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [h1] using hsum)).resolve_right hR₀_ne
            fin_cases j <;> exact hcj (by assumption)
          rw [Submodule.mem_span_singleton]
          refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
          have : c 1 • M = -(c 0 • R₀) := eq_neg_of_add_eq_zero_right hsum
          calc (-((c 1)⁻¹ * c 0)) • R₀ = (c 1)⁻¹ • (-(c 0 • R₀)) := by
                rw [smul_neg, smul_smul, neg_smul]
            _ = (c 1)⁻¹ • (c 1 • M) := by rw [← this]
            _ = M := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
        have hA_ex : ∃ A ∈ Z, A ∉ ℂ ∙ R₀ := by
          by_contra h; push Not at h
          have hle : Z ≤ ℂ ∙ R₀ := h
          have h1 : Module.finrank ℂ (ℂ ∙ R₀) ≤ 1 := by
            have hS : (ℂ ∙ R₀) = Submodule.span ℂ (Set.range (fun _ : Fin 1 => R₀)) := by
              simp [Set.range_const]
            rw [hS]; exact finrank_span_range_le (fun _ : Fin 1 => R₀)
          have h2 : Module.finrank ℂ Z ≤ Module.finrank ℂ (ℂ ∙ R₀) := Submodule.finrank_mono hle
          omega
        rcases hA_ex with ⟨A, hA, hA_not⟩
        have hB_ex : ∃ B ∈ Z, B ∉ Submodule.span ℂ (Set.range ![R₀, A]) := by
          by_contra h; push Not at h
          have hle : Z ≤ Submodule.span ℂ (Set.range ![R₀, A]) := h
          have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![R₀, A])) ≤ 2 :=
            finrank_span_range_le ![R₀, A]
          have h2 := Submodule.finrank_mono hle
          omega
        rcases hB_ex with ⟨B, hB, hB_not⟩
        have hdisj : ∀ a b : ℂ, a • A + b • B ∈ ℂ ∙ R₀ → a = 0 ∧ b = 0 := by
          intro a b hmem
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have hb : b = 0 := by
            by_contra hb0
            apply hB_not
            have hBeq : B = (b⁻¹ * c) • R₀ + (-(b⁻¹ * a)) • A := by
              have h1 : b • B = c • R₀ - a • A := by
                have : c • R₀ = a • A + b • B := hc
                rw [this]; abel
              calc B = b⁻¹ • (b • B) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
                _ = b⁻¹ • (c • R₀ - a • A) := by rw [h1]
                _ = (b⁻¹ * c) • R₀ + (-(b⁻¹ * a)) • A := by
                      rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, neg_smul]
            rw [hBeq]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          have ha : a = 0 := by
            by_contra ha0
            apply hA_not
            rw [Submodule.mem_span_singleton]
            refine ⟨a⁻¹ * c, ?_⟩
            have h1 : a • A = c • R₀ := by simpa [hb] using hc.symm
            calc (a⁻¹ * c) • R₀ = a⁻¹ • (c • R₀) := by rw [smul_smul]
              _ = a⁻¹ • (a • A) := by rw [← h1]
              _ = A := by rw [smul_smul, inv_mul_cancel₀ ha0, one_smul]
          exact ⟨ha, hb⟩
        refine ⟨A, hA, B, hB, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum : c 0 • A + c 1 • B = 0 := by simpa [Fin.sum_univ_two] using hc
          have ⟨h0, h1⟩ := hdisj (c 0) (c 1) (by rw [hsum]; exact Submodule.zero_mem _)
          intro j; fin_cases j <;> assumption
        · intro a b hr1
          have hmem : a • A + b • B ∈ Z := Z.add_mem (Z.smul_mem _ hA) (Z.smul_mem _ hB)
          have ⟨ha, hb⟩ := hdisj a b (hall_in _ hmem hr1)
          exact hr1.1 (by simp [ha, hb])
      · push Not at hex
        have hA_ex : ∃ A ∈ Z, A ≠ 0 := by
          by_contra h; push Not at h
          have : Z = ⊥ := (Submodule.eq_bot_iff Z).mpr h
          rw [this, finrank_bot] at hZ_dim; omega
        rcases hA_ex with ⟨A, hA, hA_ne⟩
        have hB_ex : ∃ B ∈ Z, B ∉ ℂ ∙ A := by
          by_contra h; push Not at h
          have h1 : Module.finrank ℂ (ℂ ∙ A) ≤ 1 := by
            have hS : (ℂ ∙ A) = Submodule.span ℂ (Set.range (fun _ : Fin 1 => A)) := by
              simp [Set.range_const]
            rw [hS]; exact finrank_span_range_le (fun _ : Fin 1 => A)
          have h2 : Module.finrank ℂ Z ≤ Module.finrank ℂ (ℂ ∙ A) := Submodule.finrank_mono h
          omega
        rcases hB_ex with ⟨B, hB, hB_not⟩
        refine ⟨A, hA, B, hB, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum : c 0 • A + c 1 • B = 0 := by simpa [Fin.sum_univ_two] using hc
          have hc1 : c 1 = 0 := by
            by_contra h1
            apply hB_not
            rw [Submodule.mem_span_singleton]
            refine ⟨-((c 1)⁻¹ * c 0), ?_⟩
            have h2 : c 1 • B = -(c 0 • A) := eq_neg_of_add_eq_zero_right hsum
            calc (-((c 1)⁻¹ * c 0)) • A = (c 1)⁻¹ • (-(c 0 • A)) := by
                  rw [smul_neg, smul_smul, neg_smul]
              _ = (c 1)⁻¹ • (c 1 • B) := by rw [← h2]
              _ = B := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hsum)).resolve_right hA_ne
          intro j; fin_cases j <;> assumption
        · intro a b
          exact hex _ (Z.add_mem (Z.smul_mem _ hA) (Z.smul_mem _ hB))
    -- Split Case B into B1 (some invertible matrix in `span {A, B}`) and B2 (all singular).
    by_cases hinv : ∃ a b : ℂ, (a • A + b • B).det ≠ 0
    · rcases hinv with ⟨a, b, hdet⟩
      let M : Matrix (Fin 3) (Fin 3) ℂ := a • A + b • B
      have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      have hMinv : IsUnit M⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hM_unit.ringInverse
      have h1unit : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ).det := by simp
      obtain ⟨N, hspMN, hliMN⟩ :
          ∃ N : Matrix (Fin 3) (Fin 3) ℂ,
            Submodule.span ℂ ({A, B} : Set _) = Submodule.span ℂ ({M, N} : Set _) ∧
            LinearIndependent ℂ ![M, N] := by
        by_cases ha : a ≠ 0
        · refine ⟨B, ?_, ?_⟩
          · ext X; simp only [Submodule.mem_span_pair, M]
            constructor
            · rintro ⟨x, y, rfl⟩
              refine ⟨x * a⁻¹, y - x * a⁻¹ * b, ?_⟩
              rw [smul_add, smul_smul, smul_smul, inv_mul_cancel_right₀ ha]; module
            · rintro ⟨x, y, rfl⟩
              refine ⟨x * a, x * b + y, ?_⟩; module
          · rw [Fintype.linearIndependent_iff]
            intro c hc
            have hsum : (c 0 * a) • A + (c 0 * b + c 1) • B = 0 := by
              have h0 : c 0 • M + c 1 • B = 0 := by simpa [Fin.sum_univ_two] using hc
              rw [← h0]; simp only [M]; module
            have h0 := Fintype.linearIndependent_iff.mp hli ![c 0 * a, c 0 * b + c 1] (by simpa [Fin.sum_univ_two] using hsum)
            have hc0 : c 0 = 0 := (mul_eq_zero.mp (h0 0)).resolve_right ha
            have hc1 : c 1 = 0 := by simpa [hc0] using h0 1
            intro j; fin_cases j <;> assumption
        · push Not at ha
          have hb : b ≠ 0 := by
            intro hb0; apply hdet; simp [ha, hb0]
          refine ⟨A, ?_, ?_⟩
          · ext X; simp only [Submodule.mem_span_pair, M, ha, zero_smul, zero_add]
            constructor
            · rintro ⟨x, y, rfl⟩
              refine ⟨y * b⁻¹, x, ?_⟩
              rw [smul_smul, inv_mul_cancel_right₀ hb, add_comm]
            · rintro ⟨x, y, rfl⟩
              refine ⟨y, x * b, ?_⟩; rw [smul_smul, add_comm]
          · rw [Fintype.linearIndependent_iff]
            intro c hc
            have hsum : c 1 • A + (c 0 * b) • B = 0 := by
              have h0 : c 0 • M + c 1 • A = 0 := by simpa [Fin.sum_univ_two] using hc
              rw [← h0]; simp only [M, ha, zero_smul, zero_add]; module
            have h0 := Fintype.linearIndependent_iff.mp hli ![c 1, c 0 * b] (by simpa [Fin.sum_univ_two] using hsum)
            have hc1 : c 1 = 0 := h0 0
            have hc0 : c 0 = 0 := (mul_eq_zero.mp (h0 1)).resolve_right hb
            intro j; fin_cases j <;> assumption
      have hnorank1_MN : ∀ x y : ℂ, ¬ IsRank1 (x • M + y • N) := by
        intro x y h
        have hmem : x • M + y • N ∈ Submodule.span ℂ ({A, B} : Set _) := by
          rw [hspMN, Submodule.mem_span_pair]; exact ⟨x, y, rfl⟩
        rw [Submodule.mem_span_pair] at hmem
        rcases hmem with ⟨u, v, huv⟩
        rw [← huv] at h
        exact hnorank1 u v h
      have hperp : HasRankLe (perp2 M N) 7 := by
        apply hasRankLe_perp2_of_equiv hMinv h1unit
        rw [Matrix.mul_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hM_unit]
        refine hasRankLe_perp2_of_one_no_rank1 ?_ ?_
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum : c 0 • (1 : Matrix (Fin 3) (Fin 3) ℂ) + c 1 • (M⁻¹ * N) = 0 := by
            simpa [Fin.sum_univ_two] using hc
          have hMN : c 0 • M + c 1 • N = 0 := by
            have := congrArg (fun X => M * X) hsum
            simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mul, Matrix.mul_zero] at this
            exact this
          exact Fintype.linearIndependent_iff.mp hliMN c (by simpa [Fin.sum_univ_two] using hMN)
        · intro x y h
          have heq : x • (1 : Matrix (Fin 3) (Fin 3) ℂ) + y • (M⁻¹ * N) =
              M⁻¹ * (x • M + y • N) * 1 := by
            simp [Matrix.mul_add, Matrix.nonsing_inv_mul _ hM_unit]
          rw [heq, isRank1_iff_mulLeftRight hMinv h1unit] at h
          exact hnorank1_MN x y h
      rw [← perp2_eq_of_span_eq hspMN] at hperp
      exact hperp.mono (hW_le A hA B hB)
    · push Not at hinv
      exact (hasRankLe_perp2_of_all_singular_no_rank1 hli hnorank1 hinv).mono (hW_le A hA B hB)

end Base3x3

/-! ## Part 6: Main Theorem `isMaxRank_of_le_min` -/

/-- For `u ≤ min 4 m` and `3 ≤ m ≤ n`, the maximal CP rank of an `m × n × (m * n - u)` complex
3-tensor is `m * n - ⌈u / 2⌉` [AS79; AL83; Bsh90; SMS10; BFZ24, (4.24)]. -/
theorem isMaxRank_of_le_min {m n u : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (hu : u ≤ min 4 m) :
    IsMaxRank [m, n, m * n - u] (m * n - u ⌈/⌉ 2) := by
  have hu4 : u ≤ 4 := le_trans hu (min_le_left _ _)
  have hupper : ∀ T : Holor ℂ [m, n, m * n - u], T.cprank ≤ m * n - u ⌈/⌉ 2 := by
    intro T
    rw [cprank_le_iff_hasRankLe]
    have hdim : Module.finrank ℂ (sliceSpan T) ≤ m * n - u :=
      finrank_span_range_le (sliceOfHolor T)
    interval_cases u
    · have h0 : m * n - (0 : ℕ) ⌈/⌉ 2 = m * n := by
        have : (0 : ℕ) ⌈/⌉ 2 = 0 := by decide
        omega
      rw [h0]
      exact hasRankLe_top.mono le_top
    · have h1 : (1 : ℕ) ⌈/⌉ 2 = 1 := by decide
      rw [h1]
      exact hasRankLe_of_finrank_le_sub_one (sliceSpan T) hdim (by nlinarith)
    · have h2 : (2 : ℕ) ⌈/⌉ 2 = 1 := by decide
      rw [h2]
      exact hasRankLe_of_finrank_le_sub_one (sliceSpan T) (by omega) (by nlinarith)
    · have h3 : (3 : ℕ) ⌈/⌉ 2 = 2 := by decide
      rw [h3]
      have hred := atkinson_stephens_reduction (m := m) (n := n) (k := 3) (r₀ := 7)
        hm (le_trans hm hmn) (by norm_num)
        (fun W₀ hW₀ => base_3x3_six_hasRankLe_seven W₀ (by simpa using hW₀))
        (sliceSpan T) hdim
      have hmn9 : 9 ≤ m * n := by nlinarith
      have heq : m * n - 3 * 3 + 7 = m * n - 2 := by omega
      rwa [heq] at hred
    · have h4 : (4 : ℕ) ⌈/⌉ 2 = 2 := by decide
      rw [h4]
      have hred := atkinson_stephens_reduction (m := m) (n := n) (k := 3) (r₀ := 7)
        hm (le_trans hm hmn) (by norm_num)
        (fun W₀ hW₀ => base_3x3_six_hasRankLe_seven W₀ (by simpa using hW₀))
        (sliceSpan T) (by omega)
      have hmn9 : 9 ≤ m * n := by nlinarith
      have heq : m * n - 3 * 3 + 7 = m * n - 2 := by omega
      rwa [heq] at hred
  obtain ⟨T, hT_ge⟩ := lower_bound_of_le_min hm hmn hu
  refine ⟨⟨T, le_antisymm (hupper T) hT_ge⟩, ?_⟩
  rintro _ ⟨T', rfl⟩
  exact hupper T'

end Arxiv.«0805.3777»
