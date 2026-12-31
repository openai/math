module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Inked
import OAI.NumberTheory.Langlands.LatticeModifications.SoloInk
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-!
# Array realization

Inked physical secants in a single badge's chip ⇒ glints
in the hall capsule, charging at schedule sigma times room
volume. Pair-sites pose at offset one throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open CategoryTheory.Langlands

open scoped Ac
open Filter

open Rates in
private lemma gap_shift [GenericKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {A B : FB C} {I : Type*}
    (s : Finset I) (x : I → Sb (gen C A)) (f : IsoA A B)
    {a b W : ℝ} (ab : a ≤ b) (bw : b ≤ W) :
    gap (s.sup fun i => genTail W b (((gen C).iso f).sub (x i)))
        (s.sup fun i => genTail W a (((gen C).iso f).sub (x i))) =
    gap (s.sup fun i => genTail b b (x i)) (s.sup fun i => genTail b a (x i)) := by
  change gap (s.sup fun i => genTail W b (((gen C).map f.hom).push (x i)))
    (s.sup fun i => genTail W a (((gen C).map f.hom).push (x i))) = _
  simp_rw [genTail_push f.hom_isIso.strictMono, ← push_fin_sup]
  rw [Seed.gap_push (show ((win W).map f.hom).Monic from ((win W).iso f).hom_monic)]
  rw [← Seed.gap_push (monic_up A bw)]
  simp only [push_fin_sup, genTail_up le_rfl bw, genTail_up ab bw]

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l} {z : Badge}


def poise {i} (y : (h.venue i).Pair) : h.pose i where
  pair j :=
    have e : h.j = j.1 := (Finset.mem_singleton.mp (h.slots ▸ j.2)).symm
    e ▸ y
  offset _ := 1

lemma pair_poise {i} (y : (h.venue i).Pair) :
    h.pair (poise y) = y := rfl

variable (h)

abbrev color (z : Badge) (i) := (h.r.s i).color z.col
abbrev side (z : Badge) (i) := (h.r.s i).side z.col
abbrev score (z : Badge) (i) := (h.r.s i).score z
abbrev sig (i) := (h.r.s i).sigma h.A

abbrev tune (z : Badge) {i} (y : (h.venue i).Pair) s :=
  (y.site s).songs (h.color z i) (h.r.micro i z)

abbrev chipcut (P : Reserve) (z : Badge) {i} (y : (h.venue i).Pair) (s) :=
  (u.vox i).chip (h.r.x z) (P.bits z) (h.tune z y s) (h.score z i)

variable {h}

open FieldSetup.Scope.Quake in
private lemma isomatch (hz : h.A = {z}) (P : Reserve) (i : u.I) :
    ∃ f, ∀ y : (h.venue i).Pair,
      (h.capsule P).cut i (poise y) =
        ((gen (u.C i)).iso f).sub (h.chipcut P z y (h.side z i)) := by
  have e := h.here (hz.symm ▸ Finset.mem_singleton_self z)
  obtain ⟨shapes,j,r,A,slots,valid,cap⟩ := h
  change z.slot = j at e
  change A = _ at hz
  subst j A

  refine ⟨r.singleIso P z i (u.V i),fun y => ?_⟩
  have ee (s) : (r.focal z i (poise y)).site s = y.site s := Site.offset_one (y.site s)
  exact (r.cut_single P z i (u.V i) (poise y)).trans (by rw [ee]; rfl)

variable (h)

abbrev density (z : Badge) (i : u.I) :=
  (f.gears S.chassis).seedDensity S.clock (h.color z i) (h.r.x z) (h.r.micro i z)
abbrev quota (P : Reserve) (z : Badge) (i : u.I) :=
  (P.bits z).quota (h.r.micro i z) (h.score z i)

variable {h}

private lemma mass (hz : h.A = {z}) (P : Reserve) (i : u.I) :
    (h.capsule P).mass i = h.quota P z i := by
  refine (h.r.quota_eq P h.A i).symm.trans ?_
  rw [hz]
  exact h.r.quota_single ..

private lemma unit (hz : h.A = {z}) (P : Reserve) (i : u.I) :
    (h.capsule P).unit i * h.sig i = h.quota P z i * h.density z i := by
  unfold capsule sig
  rw [hz]
  exact h.r.unit_single ..



lemma glint (hz : h.A = {z}) (i : u.I) {P : Reserve} {s : Bool}
    (same : ∀ y : (h.venue i).Pair, h.tune z y (h.side z i) = h.tune z y s)
    {J : Type} [Fintype J] {M : J → SeedPatch (h.venue i) s}
    {v : S.clock.Osc → ℝ} {a b c ε budget C area : ℝ}
    (ink : (u.vox i).Inked (f.gears S.chassis) (h.r.x z) (h.r.micro i z) (P.bits z)
      M (h.color z i) (h.score z i) C v a b c ε budget)
    (area_eq : (∑ j, (M j).area) = area)
    {dom : h.pose i → Prop} (sup : ∀ j, ∀ y ∈ (M j).room C v, dom (poise y))
    (bc : C*b ≤ C*c) (wide : C*c ≤ u.v.W i) :
    Glint (h.capsule P) u.v i dom (C*b) (C*c) (budget*area*h.sig i)
      ((1-ε) * (C*(c-b)) * (simplexVol v a * area) * h.sig i) := by
  classical
  obtain ⟨l,sl,small,sec⟩ := ink
  rw [area_eq] at small sec
  refine ⟨l.image poise,?_,?_,?_⟩
  · intro y hy
    obtain ⟨y,hyl,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj⟩ := sl y hyl
    exact sup j y hj

  · refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr Finset.card_image_le).trans small)
      ((h.capsule P).mass_pos i).le).trans_eq ?_
    rw [mass hz,mul_assoc _ (h.sig i), mul_comm (h.sig i), unit hz]
    unfold density
    ring
  · obtain ⟨e,eq⟩ := isomatch hz P i
    have eq' y : (h.capsule P).cut i (poise y) =
        ((gen (u.C i)).iso e).sub (h.chipcut P z y s) := by
      rw [eq]
      unfold chipcut
      rw [same]
    simp only [Finset.sup_image,Capsule.item,u.width,one_mul,Function.comp_def,eq']
    rw [gap_shift l (fun y => h.chipcut P z y s) e bc wide]
    refine le_trans ?_ sec
    rw [mul_assoc _ (h.sig i),mul_comm (h.sig i),unit hz]
    unfold density quota
    apply le_of_eq
    ring

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
