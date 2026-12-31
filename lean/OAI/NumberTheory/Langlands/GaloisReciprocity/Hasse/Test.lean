module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Torsor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ComponentTrace

/-!
# Tests invariant under presentation

We compare presentations by averaging against abstract traces.
The tests we'll use include not just traces at a Galois element
but cyclic traces involving invariants; thus the averaging method
yields even isomorphism, before semisimplification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open Langlands
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory Langlands.AG Space


variable {F K E : Type} [Field F] [Field K] [Field E]

abbrev TraceTest (F K : Type) [Field F] := ∀ X : Var F, (X.obj ⟶ X.obj) → K

structure TraceTest.Descent (t : TraceTest F K) : Prop where
  component (X : Var F) (g) : t X g ≠ 0 → X.FixesComponent g
  disjoint {I : Type} [Fintype I] {X : Var F} {Y : I → Var F}
    {i : ∀ a, (Y a).obj ⟶ X.obj} (pieces : HTheory.Pieces i)
    (g) (k : ∀ a, (Y a).obj ⟶ (Y a).obj) (comm : ∀ a, k a ≫ i a = i a ≫ g) :
    t X g = ∑ a, t (Y a) (k a)
  torsor {H : Type} [Group H] [Fintype H] {X Y : Var F}
    (π : Y.obj ⟶ X.obj) (finite : FiniteMap π.left)
    (r : H → (Y.obj ⟶ Y.obj))
    (over : ∀ h, r h ≫ π = π)
    (mul : ∀ h h', r (h*h') = r h ≫ r h')
    (fibers : FiberLaw π.left (fun h => (r h).left))
    (g k) (comm : k ≫ π = π ≫ g) :
    t X g = (Nat.card H : K)⁻¹ * ∑ h, t Y (k ≫ r h)


lemma pieces_base {Ω : Type} [Field Ω] {I : Type}
    {X : Over (spec F)} {Y : I → Over (spec F)}
    {X' : Over (spec Ω)} {Y' : I → Over (spec Ω)}
    {i : ∀ a, Y a ⟶ X} {j : ∀ a, Y' a ⟶ X'}
    (p : HTheory.Pieces i)
    (v : X'.left ⟶ X.left) (w : ∀ a, (Y' a).left ⟶ (Y a).left)
    (sq : ∀ a, IsPullback (w a) (j a).left (i a).left v) :
    HTheory.Pieces j where
  openImm a := (p.openImm a).base (sq a)
  disjoint {a b} h := by
    rw [(sq a).flip.range_ptMap, (sq b).flip.range_ptMap]
    exact (p.disjoint h).preimage _
  cover x := by
    obtain ⟨a,h⟩ := p.cover (ptMap v x)
    exact ⟨a, by rw [(sq a).flip.range_ptMap]; exact h⟩

variable (t : TraceTest F K) (j : E →+* K) (dual : Bool)

/-- Average; optionally for the dual coefficient. -/
def Datum.test (P : Datum F E) : K :=
  (Nat.card P.G : K)⁻¹ * ∑ g,
    t P.total (P.right g) * j (P.U.char (if dual then g⁻¹ else g))

def CoeffSystem.test (L : CoeffSystem F E) : K :=
  ∑ i, (L.obj i).test t j dual

variable {t}

namespace Datum

lemma test_disjoint (d : t.Descent) (P : Datum F E)
    {I : Type} [Fintype I] {Z : I → Var F}
    {i : ∀ a, (Z a).obj ⟶ P.X.obj}

    (p : HTheory.Pieces i) :
    P.test t j dual = ∑ a, (P.restrict (i a)).test t j dual := by
  let v (a) : (P.restrict (i a)).total.obj ⟶ P.total.obj :=
    Over.homMk (pb.fst P.T.π (i a).left) (by
      change pb.fst P.T.π (i a).left ≫ _ ≫ _ = _
      rw [← Category.assoc, pb.condition, Category.assoc, Over.w]
      rfl)
  have pv : HTheory.Pieces v := pieces_base p P.T.π (fun _ => pb.snd ..)
    (fun _ => (pb.isPullback ..).flip)
  have e (g : P.G) := d.disjoint pv (P.right g)
    (fun a => (P.restrict (i a)).right g) (fun a => rfl)
  unfold test
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  rfl

/-- One side of the comparison in the common refinement torsor. -/
private lemma test_product
    (d : t.Descent) (P : Datum F E)
    {H : Type} [Group H] [Fintype H] (S : TorsorCover H P.X.obj.left)
    (W : Var F)
    (p : W.obj ⟶ P.total.obj) (q : W.obj.left ⟶ S.Y)
    (sq : IsPullback q p.left S.π P.T.π)
    (k : P.G → H → (W.obj ⟶ W.obj))
    (hp : ∀ g h, k g h ≫ p = p ≫ P.right g)
    (hq : ∀ g h, (k g h).left ≫ q = q ≫ S.right h) :
    P.test t j dual = (Nat.card P.G : K)⁻¹ * (Nat.card H : K)⁻¹ *
      ∑ g, ∑ h, t W (k g h) * j (P.U.char (if dual then g⁻¹ else g)) := by
  have hp' (g h) : (k g h).left ≫ p.left = p.left ≫ (P.right g).left :=
    congrArg Over.Hom.left (hp g h)
  have over (h) : k 1 h ≫ p = p := by rw [hp, P.right_one, Category.comp_id]
  have mul (g h g' h') : k g h ≫ k g' h' = k (g*g') (h*h') := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    apply sq.hom_ext
    · rw [Category.assoc, hq, ← Category.assoc, hq, hq, S.mul, Category.assoc]
    · rw [Category.assoc, hp', ← Category.assoc, hp', hp', P.right_mul, Over.comp_left,
        Category.assoc]
  have e (g) := d.torsor p (S.finite.base sq) (k 1) over
    (fun _ _ => by rw [mul, mul_one])
    (S.fibers.base sq _ (hq 1) (fun h => congrArg Over.Hom.left (over h)))
    (P.right g) (k g 1) (hp g 1)
  rw [test]
  simp_rw [e, mul, mul_one, one_mul]
  rw [mul_assoc, Finset.mul_sum (a := (Nat.card H : K)⁻¹)]
  simp_rw [mul_assoc, Finset.sum_mul]

variable {X : Var F} {G H : Type} [Group G] [Group H]
  {T : TorsorCover G X.obj.left} {S : TorsorCover H X.obj.left}
  {U : FRep E G} {V : FRep E H}

lemma char_on_fix (h : T.Identify S U V) (g : G × H)
    (x) (hx : ptMap (T.pairRight S g) x ∈ connectedComponent x) :
    U.char (if dual then g.1⁻¹ else g.1) = V.char (if dual then g.2⁻¹ else g.2) := by
  obtain ⟨e,lc,r⟩ := h
  have ex (u) : e x (U.ρ g.1 u) = V.ρ g.2 (e x u) := by
    rw [r g x u, lc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      hx mem_connectedComponent]
  have inv (u) : e x (U.ρ g.1⁻¹ u) = V.ρ g.2⁻¹ (e x u) := by
    have := congrArg (V.ρ g.2⁻¹) (ex (U.ρ g.1⁻¹ u)).symm
    rw [← Module.End.mul_apply, ← Module.End.mul_apply (U.ρ _), ← map_mul, ← map_mul,
      inv_mul_cancel, mul_inv_cancel, map_one, map_one] at this
    exact this
  rw [FRep.char, FRep.char, ← LinearMap.trace_conj' _ (e x)]
  congr 1
  ext v
  change e x (U.ρ _ ((e x).symm v)) = _
  split
  · rw [inv, LinearEquiv.apply_symm_apply]
  · rw [ex, LinearEquiv.apply_symm_apply]

lemma test_eq [Fintype G] [Fintype H] (d : t.Descent) (id : T.Identify S U V) :
    test t j dual ⟨X, G, T, U⟩ = test t j dual ⟨X, H, S, V⟩ := by
  let P : Datum F E := ⟨X,G,T,U⟩
  let Q : Datum F E := ⟨X,H,S,V⟩
  let W : Var F := {
    obj := Over.mk (pb.fst T.π S.π ≫ T.π ≫ X.obj.hom)
    smooth := (S.etale.smooth.pb_fst T.π).comp P.total.smooth
    proper := (S.finite.proper.pb_fst T.π).comp P.total.proper
  }
  let p : W.obj ⟶ P.total.obj := Over.homMk (pb.fst T.π S.π) rfl
  let q : W.obj ⟶ Q.total.obj := Over.homMk (pb.snd T.π S.π) (by
    change pb.snd T.π S.π ≫ S.π ≫ X.obj.hom = _
    rw [← Category.assoc, ← pb.condition]
    rfl)
  let k (g : P.G) (h : Q.G) : W.obj ⟶ W.obj :=
    Over.homMk (T.pairRight S (g,h)) (by
      change pb.fst T.π S.π ≫ T.right g ≫ T.π ≫ X.obj.hom = _
      erw [← Category.assoc (T.right g), T.over]
      rfl)
  have a := test_product j dual d P S W p q.left (pb.isPullback ..).flip k
    (fun _ _ => rfl) (fun _ _ => rfl)
  have b := test_product j dual d Q T W q p.left (pb.isPullback ..) (fun h g => k g h)
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine a.trans (Eq.trans ?_ b.symm)
  rw [mul_comm ((Nat.card P.G : K)⁻¹),Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases hz : t W (k g h) = 0
  · rw [hz, zero_mul, zero_mul]
  obtain ⟨x,hx⟩ := d.component _ _ hz
  exact congrArg (fun a => t W (k g h) * j a) (char_on_fix dual id (g,h) x hx)

end Datum

theorem CoeffSystem.Identification.test_eq (d : t.Descent)
    {L M : CoeffSystem F E} (r : L.Identification M) :
    L.test t j dual = M.test t j dual := by
  classical
  unfold CoeffSystem.test
  simp_rw [fun i => Datum.test_disjoint j dual d _ (r.left i),
    fun i => Datum.test_disjoint j dual d _ (r.right i)]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  let e : (Σ i, {k // r.mask i k}) ≃ (Σ k, {i // r.mask i k}) :=
    ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => ⟨x.2.1,x.1,x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ (fun ⟨i, k, u⟩ => Datum.test_eq j dual d (r.compare i k u))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
