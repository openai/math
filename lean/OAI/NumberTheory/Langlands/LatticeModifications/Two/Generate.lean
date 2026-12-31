module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Interval
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Rational

public import Mathlib.RingTheory.WittVector.Frobenius
import OAI.NumberTheory.Langlands.After

/-!
# Choosing a Frobenius-compatible frame

If there is a fixed-generated reference lattice, then over *any*
residue field (in the setup of this file) every stable lattice is fixed-generated.
Thus no Lang theorem/base extension needed for the dictionary.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
open Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open Return

variable {k R V : Type} [Field k] [CommRing R] [AddCommGroup V] [Module R V]
    {q n i j : ℕ} {z : R} {π : R →+* k} {L M P : Submodule R V}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {σ : R ≃+* R} {f : V ≃ₛₗ[(σ : R →+* R)] V}

namespace Generate

structure Link (q : ℕ) (z : R) (π : R →+* k) (σ : R ≃+* R) : Prop where
  leg : Leg z π
  fix : σ z = z
  comp (x) : π (σ x) = π x ^ q
  lift (u : k) (hu : u ^ q = u) : ∃ x, π x = u ∧ σ x = x

def wall (f : V ≃ₛₗ[(σ : R →+* R)] V) (L : Submodule R V) :=
  Submodule.span R {v ∈ L | f v = v}

def Gen (f : V ≃ₛₗ[(σ : R →+* R)] V) (L : Submodule R V) : Prop :=
  L ≤ wall f L

lemma Gen.elim (g : Gen f L) (M : Submodule R V)
    (h : ∀ v ∈ L, f v = v → v ∈ M) : L ≤ M :=
  g.trans (Submodule.span_le.mpr (fun _ p => h _ p.1 p.2))

lemma add_wall {v : V} (m : v ∈ M) (h : f v = v) : v ∈ wall f M :=
  Submodule.subset_span ⟨m,h⟩


lemma Gen.into (g : Gen f L) (x : L) : f x.val ∈ L :=
  g.elim (L.comap f.toLinearMap) (fun _ hv e => by
    change f _ ∈ L; rw [e]; exact hv) x.property

lemma Gen.stable (g : Gen f L) : turn f L = L :=
  le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact g.into ⟨x,hx⟩)
    (g.elim _ (fun x hx e => ⟨x,hx,e⟩))

lemma Gen.subtype (g : Gen f L) (M : Submodule R L)
    (h : ∀ v : L, f v.val = v.val → v ∈ M) (x : L) : x ∈ M := by
  obtain ⟨y,hy,e⟩ := g.elim (M.map L.subtype)
    (fun v hv e => ⟨⟨v,hv⟩,h _ e,rfl⟩) x.property
  exact (Subtype.ext e : y=x) ▸ hy

private lemma basis (g : Gen f L) (leg : Leg z π) (top : IsLattice z n L) :
    ∃ b : Module.Basis (Fin n) k (Change π L),
      ∀ i, ∃ v : L, f v.val = v.val ∧ toChange π L v = b i := by
  let S := (toChange π L) '' {v : L | f v.val = v.val}
  have hs : ⊤ ≤ Submodule.span k S := by
    intro u _
    obtain ⟨x,rfl⟩ := leg.surj_change u
    exact g.subtype ((Submodule.span k S).comap (toChange π L))
      (fun v e => Submodule.subset_span ⟨v,e,rfl⟩) x

  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent k S
  let b := Module.Basis.mk hi (by simpa [hspan] using hs)
  have hr := top.hasRank.baseChange (isBC_toChange π L)
  have := hr.finite
  let e : B ≃ Fin n := (b.indexEquiv (Module.finBasis k _)).trans (finCongr hr.finrank)
  refine ⟨b.reindex e,fun i => ?_⟩
  rw [Module.Basis.reindex_apply,show b = Module.Basis.mk .. from rfl,Module.Basis.mk_apply]
  exact hB (e.symm i).property

variable (lnk : Link q z π σ)
include lnk

lemma scale (x : V) : f (z • x) = z • f x := by
  rw [f.map_smulₛₗ,show (σ : R →+* R) z = z from lnk.fix]

lemma Gen.shrink (g : Gen f L) (h : z • L ≤ M) :
    z • L ≤ wall f M := by
  rintro _ ⟨x,hx,rfl⟩
  exact g.elim (divide z (wall f M)) (fun x hx e =>
    add_wall (h ⟨x,hx,rfl⟩) (by change f (z • x) = z • x; rw [scale lnk,e])) hx


lemma frame (g : Gen f L) (top : IsLattice z n L) :
    ∃ T : Portrait q n z π L f, ∀ u : Fin n → k, (∀ i, u i ^ q = u i) →
      ∃ v : L, T.red v = u ∧ f v.val = v.val := by
  obtain ⟨b,hb⟩ := basis g lnk.leg top
  choose v hv bv using hb
  let T : Interval n z π L := {
    leg := lnk.leg
    top := top
    red := b.equivFun.toLinearMap.comp (toChange π L)
    surj := b.equivFun.surjective.comp lnk.leg.surj_change
    ker := fun x => by
      change b.equivFun _ = 0 ↔ _
      rw [map_eq_zero_iff _ b.equivFun.injective,lnk.leg.change_eq_zero]
      exact ⟨by rintro ⟨y,rfl⟩; exact ⟨_, y.property,rfl⟩,
        by rintro ⟨y,hy,e⟩; exact ⟨⟨y,hy⟩,Subtype.ext e⟩⟩
  }
  let make (a : Fin n → R) : L := ∑ i, a i • v i
  have eq (a) : T.red (make a) = fun i => π (a i) := by
    change b.equivFun (toChange π L _) = _
    ext j
    simp [make, map_smulₛₗ, bv, Finsupp.single_apply]
  have fr (a) : f (make a).val = (make (fun i => σ (a i))).val := by
    simp [make, map_smulₛₗ, hv]

  have move (x y : L) (e : f x.val = y.val) :
      T.red y = fun i => T.red x i ^ q := by
    choose a ha using fun i => lnk.leg.surjective (T.red x i)
    obtain ⟨d,hd,ed⟩ := (T.ker (x - make a)).mp (by rw [map_sub,eq,funext ha,sub_self])
    have eu : T.red (y - make (fun i => σ (a i))) = 0 := by
      refine (T.ker _).mpr ⟨f d,g.into ⟨d,hd⟩,?_⟩
      change z • d = _ at ed
      change z • f d = y.val - _
      rw [← scale lnk, ed, Submodule.coe_sub,map_sub,e,fr]
    rw [map_sub,eq,sub_eq_zero] at eu
    rw [eu]
    exact funext (fun i => by rw [lnk.comp,ha])
  refine ⟨⟨T,g.stable,move⟩,fun u h => ?_⟩
  choose a ha fa using fun i => lnk.lift (u i) (h i)
  exact ⟨make a,(eq _).trans (funext ha), by rw [fr,funext fa]⟩


lemma Gen.divided (g : Gen f L) (top : IsLattice z n L) : Gen f (divide z L) := by
  have h : L ≤ z • wall f (divide z L) := by
    apply g.elim; intro x hx e
    obtain ⟨y,rfl⟩ := top.invertible.2 x
    exact ⟨y,add_wall (show y ∈ divide z L from hx)
      (top.invertible.1 ((scale lnk y).symm.trans e)), rfl⟩
  intro v hv
  obtain ⟨y,hy,e⟩ := h (show z • v ∈ L from hv)
  exact top.invertible.1 e ▸ hy

variable [Power k q]

lemma descend (g : Gen f L) (top : IsLattice z n L) (hm : turn f M ≤ M)
    (hl : z • L ≤ M) (hu : M ≤ L) : Gen f M := by
  obtain ⟨T,fix⟩ := frame lnk g top
  obtain ⟨U,e⟩ := T.exists_lift hl hu
  have s (x : L) : x.val ∈ M ↔ T.red x ∈ U := e ▸ T.mem U x
  have pow (u) (h : u ∈ U) : (fun i => u i ^ q) ∈ U := by
    obtain ⟨x,rfl⟩ := T.surj u
    rw [← T.power x ⟨_,g.into x⟩ rfl]
    exact (s _).mp (hm ⟨_,(s x).mpr h,rfl⟩)

  have : wall f M ≤ L := (Submodule.span_le.mpr (fun _ p => hu p.1))
  obtain ⟨W,d⟩ := T.exists_lift (g.shrink lnk hl) this
  have eq := fixed_generated (σ := power q (CommAlgCat.of k k)) U pow
  have le : U ≤ W := by
    refine eq.ge.trans (Submodule.span_le.mpr ?_)
    rintro u ⟨h,one⟩
    obtain ⟨x,rfl,hx⟩ := fix u one
    exact (T.mem W x).mp (d.ge (add_wall ((s x).mpr h) hx))
  exact e.ge.trans (((T.le_iff U W).mpr le).trans d.le)

lemma below (hm : turn f M ≤ M) (g : Gen f L) (top : IsLattice z n L)
    (hu : M ≤ L) (a : ℕ) (hl : z ^ a • L ≤ M) : Gen f M := by
  induction a generalizing L with
  | zero =>
    rw [pow_zero,one_smul] at hl
    rwa [hu.antisymm hl]
  | succ a ih =>
    let N := M ⊔ z • L
    have mn : M ≤ N := le_sup_left
    have nl : N ≤ L := sup_le hu (shrink_le ..)
    have s : turn f N ≤ N := by
      unfold turn
      rw [Submodule.map_le_iff_le_comap]
      refine sup_le (fun x hx => mn (hm ⟨x,hx,rfl⟩)) ?_
      rintro _ ⟨x,hx,rfl⟩
      change f (z • x) ∈ N
      rw [scale lnk]
      exact (show z • L ≤ N from le_sup_right) ⟨_,g.into ⟨x,hx⟩,rfl⟩
    refine ih (descend lnk g top s le_sup_right nl)
      (Interval.lattice_of_between top lnk.leg le_sup_right nl) mn ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu',_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    change z^a • (u + z • v) ∈ M
    rw [smul_add,← mul_smul,← pow_succ]
    exact M.add_mem (M.smul_mem _ hu') (hl ⟨_,hv,rfl⟩)


lemma transfer (g : Gen f L) (top : IsLattice z n L)
    (hm : turn f M ≤ M) (t : IsLattice z n M) : Gen f M := by
  obtain ⟨a,ha⟩ := together t top
  induction a generalizing L with
  | zero =>
    rw [pow_zero,one_smul] at ha
    obtain ⟨b,hb⟩ := together top t
    exact below lnk hm g top ha b hb
  | succ a ih =>
    refine ih (g.divided lnk top) top.divide ?_
    rintro _ ⟨x,hx,rfl⟩
    change z • (z ^ a • x) ∈ L
    rw [← mul_smul,← pow_succ']
    exact ha ⟨_,hx,rfl⟩

theorem portrait (g : Gen f L) (top : IsLattice z n L)
    (hm : turn f M ≤ M) (t : IsLattice z n M) :
    Nonempty (Portrait q n z π M f) :=
  (frame lnk (transfer lnk g top hm t) t).nonempty

end Generate
end OAI.NumberTheory.Langlands.LatticeModifications.Two

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open Generate Return

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p n : ℕ} [Fact p.Prime] {k V : Type} [Field k] [CharP k p] [PerfectRing k p]
    [AddCommGroup V] [Module (WittVector p k) V]
    {L M : Submodule (WittVector p k) V}

lemma wittPower (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    Power k p := ⟨p,1, Fact.out,inferInstance,by decide,(pow_one _).symm⟩

lemma wittLink : Link p (p : WittVector p k)
    WittVector.constantCoeff (WittVector.frobeniusEquiv p k) where
  leg := leg_p ..
  fix := map_natCast _ _
  comp x := WittVector.coeff_frobenius_charP p x 0
  lift u hu := by
    refine ⟨WittVector.mk p (fun _ => u),rfl,?_⟩
    ext i
    exact (WittVector.coeff_frobenius_charP _ _ i).trans hu

/-- In a Witt ambient space with usual Frobenius (expressed by
having a fixed-generated reference lattice), the portrait exists
for the interval of any Frobenius-stable lattice. -/
theorem witt_interval
    (f : V ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] V)
    (reference : IsLattice (p : WittVector p k) n L)
    (standard : Gen f L)
    (lattice : IsLattice (p : WittVector p k) n M)
    (stable : turn f M ≤ M) :
    Nonempty (Portrait p n (p : WittVector p k) WittVector.constantCoeff M f) :=

  have := wittPower p k
  portrait wittLink standard reference stable lattice

end OAI.NumberTheory.Langlands.LatticeModifications.Two
