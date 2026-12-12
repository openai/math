module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# The torus action of a mixed Hodge structure

It acts by the prescribed characters on the Deligne splitting. It determines
the mixed Hodge structure and characterizes morphisms. This also gives us
the filtrations and characterspaces in systems compatible with MHS.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix DirectSum

variable {n m : Type}

lemma conjSub_eq_twistSub (S : Submodule ℂ (n → ℂ)) :
    conjSub S = twistSub Complex.conjAe.toRingEquiv S :=
  Submodule.ext fun x => (mem_conjSub S x).trans
    (mem_twistSub Complex.conjAe.toRingEquiv S (x := x)).symm

lemma DefinedOver.conjSub_eq {S : Submodule ℂ (n → ℂ)}
    (h : DefinedOver ℚ (SetLike.coe S)) : conjSub S = S :=
  (conjSub_eq_twistSub _).trans (h.twistSub_eq (.rat _))

variable {f : Matrix m n ℂ}

lemma IsRationalPoint.conjSub_map [Fintype n] (h : IsRationalPoint ℚ f) (S) :
    conjSub (S.map f.mulVecLin) = (conjSub S).map f.mulVecLin := by
  rw [conjSub_eq_twistSub, twistSub_map, h _ (.rat _), conjSub_eq_twistSub]

lemma IsRationalPoint.conjSub_comap [Fintype n] (h : IsRationalPoint ℚ f) (S) :
    conjSub (S.comap f.mulVecLin) = (conjSub S).comap f.mulVecLin := by
  rw [conjSub_eq_twistSub, twistSub_comap, h _ (.rat _), conjSub_eq_twistSub]


variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma exists_hodge_action {A : ℤ × ℤ → Submodule ℂ (n → ℂ)} (h : IsInternal A) :
    ∃ T : HT →* GL n ℂ, ∀ i, A i ≤ hodgeSpace T i := by
  let P (t : HT) := h.lift fun i => hodgeChar i t • (A i).subtype
  have hP (t : HT) {i v} (hv : v ∈ A i) : P t v = hodgeChar i t • v :=
    h.lift_apply _ hv
  let ρ : HT →* Module.End ℂ (n → ℂ) := {
    toFun := P
    map_one' := h.ext_linear fun i v hv => by rw [hP _ hv, map_one, one_smul]; rfl
    map_mul' t s := h.ext_linear fun i v hv => by
      change _ = P t (P s v)
      rw [hP _ hv, hP _ hv, map_smul, hP _ hv, map_mul, mul_smul, smul_comm]
  }
  refine ⟨(LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp ρ).toHomUnits, fun i v hv =>
    mem_hodgeSpace.mpr fun t => ?_⟩
  exact (LinearMap.toMatrix'_mulVec (P t) v).trans (hP _ hv)

lemma hodgeSpace_eq_of_le {A : ℤ × ℤ → Submodule ℂ (n → ℂ)} (h : IsInternal A)
    (T : HT → GL n ℂ) (hle : ∀ i, A i ≤ hodgeSpace T i) :
    hodgeSpace T = A := by
  have hT : Exhausts T := top_unique (h.submodule_iSup_eq_top.ge.trans (iSup_mono hle))
  exact (h.eq_of_le hT.isInternal hle).symm


namespace MHS

variable (M : MHS n) (N : MHS m)

lemma conjSub_W (w : ℤ) : conjSub (M.W w) = M.W w :=
  (M.defined_W w).conjSub_eq

lemma conjSub_piece (i : ℤ × ℤ) :
    conjSub (M.piece i) = delignePiece M.W (fun q => conjSub (M.F q)) M.F i := by
  rw [piece, orderIso_delignePiece]
  simp only [M.conjSub_W, conjSub_conjSub]

theorem conjSub_piece_le (p q : ℤ) :
    conjSub (M.piece (q,p)) ≤ M.piece (p,q) ⊔ part M.piece (fun i => i.1 < p ∧ i.2 < q) :=
  (M.conjSub_piece (q,p)).le.trans (M.opposed.swap_piece_le p q)

lemma internal : IsInternal M.piece := M.opposed.internal

lemma iSup_piece : ⨆ i, M.piece i = ⊤ := M.opposed.iSup_piece

lemma W_eq (w : ℤ) : M.W w = part M.piece (fun i => i.1 + i.2 ≤ w) := M.opposed.W_eq_part w

lemma F_eq (p : ℤ) : M.F p = part M.piece (fun i => p ≤ i.1) := M.opposed.F_eq_part p

lemma piece_le_W (i) : M.piece i ≤ M.W (i.1 + i.2) := delignePiece_le_W ..

lemma piece_le_F (i) : M.piece i ≤ M.F i.1 := delignePiece_le_F ..

theorem action_spec : ∀ i, M.piece i ≤ hodgeSpace M.action i :=
  Classical.epsilon_spec (exists_hodge_action M.internal)

lemma hodgeSpace_eq : hodgeSpace M.action = M.piece :=
  hodgeSpace_eq_of_le M.internal _ M.action_spec


lemma mem_piece {i v} :
    v ∈ M.piece i ↔ ∀ t, (M.action t).val *ᵥ v = hodgeChar i t • v := by
  rw [← M.hodgeSpace_eq, mem_hodgeSpace]

lemma action_mulVec (t : HT) {i v} (hv : v ∈ M.piece i) :
    (M.action t).val *ᵥ v = hodgeChar i t • v :=
  M.mem_piece.mp hv t

lemma mu_mulVec (t : ℂˣ) {i v} (hv : v ∈ M.piece i) :
    (M.mu t).val *ᵥ v = (t : ℂ) ^ i.1 • v := by
  simp [mu_apply, M.action_mulVec _ hv, hodgeChar_apply]

lemma exhausts : Exhausts M.action := by
  rw [Exhausts, M.hodgeSpace_eq, M.iSup_piece]

lemma regular_action : Regular M.action :=
  M.exhausts.regular

lemma regular_mu : Regular M.mu :=
  M.regular_action.comp (show Regular (fun t : ℂˣ => (t, (1 : ℂˣ))) by fun_prop)

@[elab_as_elim]
lemma induction {motive : (n → ℂ) → Prop} (v : n → ℂ)
    (piece : ∀ i, ∀ x ∈ M.piece i, motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive v :=
  M.exhausts.induction v (by rwa [M.hodgeSpace_eq]) add

lemma matrix_ext {k : Type*} {A B : Matrix k n ℂ}
    (h : ∀ i, ∀ x ∈ M.piece i, A *ᵥ x = B *ᵥ x) :
    A = B :=
  M.exhausts.ext (by rwa [M.hodgeSpace_eq])


lemma action_eq {t : HT} {g : GL n ℂ}
    (h : ∀ i, ∀ x ∈ M.piece i, g.val *ᵥ x = hodgeChar i t • x) :
    M.action t = g :=
  Units.ext (M.matrix_ext fun i _ hx => (M.action_mulVec t hx).trans (h i _ hx).symm)

lemma piece_injective : Function.Injective (piece (n := n)) :=
  fun A B e => MHS.ext
    (funext fun w => by rw [A.W_eq, B.W_eq, e])
    (funext fun p => by rw [A.F_eq, B.F_eq, e])

lemma action_injective : Function.Injective (action (n := n)) :=
  fun A B e => piece_injective (by rw [← A.hodgeSpace_eq, ← B.hodgeSpace_eq, e])

theorem piece_unique {A : ℤ × ℤ → Submodule ℂ (n → ℂ)}
    (hspan : ⨆ i, A i = ⊤)
    (h : ∀ i, A i ≤ M.W (i.1 + i.2) ⊓ M.F i.1)
    (hc : ∀ p q, conjSub (A (q,p)) ≤ A (p,q) ⊔ part A (fun i => i.1 < p ∧ i.2 < q)) :
    A = M.piece := by
  refine M.opposed.unique (J := fun i => conjSub (A i)) hspan h ?_ ?_
  · intro i
    simpa only [map_inf, M.conjSub_W] using conjSub.monotone (h i)
  · intro p q
    simpa only [part, conjSub_conjSub, map_sup, map_iSup] using conjSub.monotone (hc q p)


lemma map_piece_iff :
    (∀ i, (M.piece i).map f.mulVecLin ≤ N.piece i) ↔
      ∀ t, f * (M.action t).val = (N.action t).val * f := by
  constructor
  · intro h t
    refine M.matrix_ext fun i x hx => ?_
    have hfx : f *ᵥ x ∈ N.piece i := h i ⟨x, hx, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, M.action_mulVec _ hx, N.action_mulVec _ hfx,
      mulVec_smul]
  · rintro h i _ ⟨x, hx, rfl⟩
    rw [mulVecLin_apply]
    refine N.mem_piece.mpr fun t => ?_
    rw [mulVec_mulVec, ← h, ← mulVec_mulVec, M.action_mulVec _ hx, mulVec_smul]

variable {M N}

lemma IsHom.map_conj (h : M.IsHom N f) (p) :
    (conjSub (M.F p)).map f.mulVecLin ≤ conjSub (N.F p) := by
  rw [← h.rat.conjSub_map]
  exact conjSub.monotone (h.map_F p)

lemma IsHom.triple (h : M.IsHom N f) :
    TripleMap M.W M.F (fun q => conjSub (M.F q))
      N.W N.F (fun q => conjSub (N.F q)) f.mulVecLin :=
  ⟨h.map_W, h.map_F, h.map_conj⟩

lemma IsHom.map_piece (h : M.IsHom N f) (i) :
    (M.piece i).map f.mulVecLin ≤ N.piece i :=
  h.triple.map_piece i

lemma IsHom.comm (h : M.IsHom N f) (t) :
    f * (M.action t).val = (N.action t).val * f :=
  (M.map_piece_iff N).mp h.map_piece t


lemma IsHom.strict_piece (h : M.IsHom N f) (i) :
    (M.piece i).map f.mulVecLin = f.mulVecLin.range ⊓ N.piece i :=
  h.triple.strict_piece M.opposed N.opposed i

lemma IsHom.strictW (h : M.IsHom N f) (w) :
    (M.W w).map f.mulVecLin = f.mulVecLin.range ⊓ N.W w :=
  h.triple.strictW M.opposed N.opposed w

lemma IsHom.strictF (h : M.IsHom N f) (p) :
    (M.F p).map f.mulVecLin = f.mulVecLin.range ⊓ N.F p :=
  h.triple.strictF M.opposed N.opposed p

theorem isHom_iff :
    M.IsHom N f ↔ IsRationalPoint ℚ f ∧ ∀ t, f * (M.action t).val = (N.action t).val * f := by
  refine ⟨fun h => ⟨h.rat, h.comm⟩, ?_⟩
  rw [← M.map_piece_iff]
  rintro ⟨hQ, h⟩
  exact ⟨hQ, fun _ => by rw [M.W_eq, N.W_eq]; exact map_part_le h _,
    fun _ => by rw [M.F_eq, N.F_eq]; exact map_part_le h _⟩

lemma isHodge_iff {v} :
    M.IsHodge v ↔ IsRationalPoint ℚ v ∧ v ∈ M.piece (0,0) := by
  constructor
  · rintro ⟨hv, hw, hf⟩
    refine ⟨hv, inf_le_delignePiece _ _ _ (0,0) ?_⟩
    refine ⟨⟨hw, hf⟩, (mem_conjSub _ _).mpr ?_⟩
    rw [show star v = v from hv Complex.conjAe.toRingEquiv (.rat _)]
    exact hf
  · exact fun ⟨hv, h⟩ => ⟨hv, M.piece_le_W _ h, M.piece_le_F _ h⟩

lemma isHodge_iff_action {v} :
    M.IsHodge v ↔ IsRationalPoint ℚ v ∧ ∀ t, (M.action t).val *ᵥ v = v := by
  simp [isHodge_iff, M.mem_piece, hodgeChar_apply]

end MHS

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m} {h : HT → I}
variable {M M' : MHS n} {N : MHS m}

lemma IsHom.toMHS (hf : X.IsHom Y f) (hX : X.HasMHS h M) (hY : Y.HasMHS h N) :
    M.IsHom N f :=
  MHS.isHom_iff.mpr ⟨hf.rat, fun _ => by rw [← hX.act, ← hY.act]; exact hf.comm _⟩

lemma HasMHS.unique (hM : X.HasMHS h M) (hM' : X.HasMHS h M') : M = M' :=
  MHS.action_injective <| MonoidHom.ext fun t => (hM.act t).symm.trans (hM'.act t)

lemma HasMHS.hodgePiece_eq (hM : X.HasMHS h M) :
    X.hodgePiece h = M.piece := by
  rw [hodgePiece, funext hM.act, M.hodgeSpace_eq]


lemma HasMHS.W_eq (hM : X.HasMHS h M) : X.W h = M.W := by
  funext w
  rw [W, hM.hodgePiece_eq, M.W_eq]
  rfl

lemma HasMHS.F_eq (hM : X.HasMHS h M) : X.F h = M.F := by
  funext p
  rw [F, hM.hodgePiece_eq, M.F_eq]
  rfl

namespace IsMHS

variable (hX : X.IsMHS h)
include hX

lemma exhausts : X.Exhausts h := by
  obtain ⟨M, hM⟩ := hX
  rw [Exhausts, funext hM.act]
  exact M.exhausts

lemma opposed :
    IsOpposed (X.W h) (X.F h) (fun q => conjSub (X.F h q)) := by
  obtain ⟨M, hM⟩ := hX
  rw [hM.W_eq, hM.F_eq]
  exact M.opposed

lemma defined_W (w : ℤ) : DefinedOver ℚ (SetLike.coe (X.W h w)) := by
  obtain ⟨M, hM⟩ := hX
  rw [hM.W_eq]
  exact M.defined_W w

lemma defined_FdR (p : ℤ) : DefinedOver K (SetLike.coe (X.FdR h p)) := by
  obtain ⟨M, hM⟩ := hX
  rw [FdR, hM.F_eq]
  exact hM.defined p

/-- Canonical associated mixed Hodge structure. -/
def mhs (hX : X.IsMHS h) : MHS n where
  W := X.W h
  F := X.F h
  defined_W := hX.defined_W
  opposed := hX.opposed


lemma mhs_eq (hM : X.HasMHS h M) : hX.mhs = M :=
  MHS.ext hM.W_eq hM.F_eq

lemma hasMHS : X.HasMHS h hX.mhs := by
  obtain ⟨M, hM⟩ := id hX
  rwa [hX.mhs_eq hM]

@[simp]
lemma mhs_W : hX.mhs.W = X.W h := rfl

@[simp]
lemma mhs_F : hX.mhs.F = X.F h := rfl

lemma mhs_action (t) : hX.mhs.action t = X.T (h t) :=
  (hX.hasMHS.act t).symm

lemma mhs_piece : hX.mhs.piece = X.hodgePiece h :=
  hX.hasMHS.hodgePiece_eq.symm

lemma mhs_mt : hX.mhs.mt = X.mt h :=
  hX.hasMHS.mt_eq.symm

lemma delignePiece_eq :
    delignePiece (X.W h) (X.F h) (fun q => conjSub (X.F h q)) = X.hodgePiece h :=
  hX.mhs_piece

end IsMHS

end RSys
end OAI.NumberTheory.Transcendence.Groups
