module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Ingress.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Shines.SeatPlate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plate
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.PicturePrice
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Rapids
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-! Reframing prices and earnings. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ingress

open CategoryTheory.Langlands

open Campaign Emolument PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

section Frame

open Wall
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
    {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
    {c : Census} {I : Type} {U : UFrame I}

-- As for raw_eq, but any choice of frame, not just the scroll's standard one.
private lemma raw_fee (h : c.Shines) (hk : c.accept k) (X : D.Rig)
    (G : g.Guard y Z) {v : I → Venue l y} {v0}
    (fit : D.Fits (G.tags v0)) (lim : Venue.Limit U Z v v0) (d) :
    ∀ᶠ i in U.f, ∀ (s : (v i).Pose Z) (f : (g.scene g.base (G.tags (v i))).Framed),
      f.strings = Rise.strings _ (G.sites le_rfl s) →
      (k.lamp X (G.tags v0)).raw (G.watcher v) G.views d i s =
        X.M.measure X.r D.stamp.t f.pilot (g.stone _ (G.sites le_rfl s)) d := by
  obtain ⟨r,reg⟩ := (h.proper hk fit X).regular d
  filter_upwards [(G.watcher v).close G.views lim (G.sees v0) r] with i hi s f eq
  erw [Statute.raw,G.watcher_label]
  symm
  apply (k.cal fit X).plate d hi.symm
  · intro z hz
    exact reg.plateau _ le_rfl _ _ _ hz
  · erw [eq, ← G.watcher_strings]
    exact (hi.rep_cross _).symm

public theorem still [HaveLocale] (h : c.Shines) (l : S.Scope p) : Still (c.emblem l) := by
  intro I U y r A hr Z σ L hz ok
  subst Z
  obtain ⟨_,_,_,_,_,k,G,w,hk,⟨s,rfl⟩,fit⟩ := ok
  intro b hb
  obtain ⟨X,hx,d,rfl⟩ := k.costs hb
  filter_upwards [raw_fee h hk X G fit hr.v d,
    h.raw_eq hk X hx G G.views fit hr.v d] with i e eq x y hf
  obtain ⟨f,g,fx,gy,same⟩ := hf.frames G X
  rw [s.eq_loc le_rfl, s.eq_loc le_rfl, ← eq, ← eq, e x f fx, e y g gy, same]

end Frame

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} [Serre.Available.{0}]
    {H : Fleet R p} {π : Legend.Patch l}

open scoped Ac

public theorem border (gate : Gate.{0} π) (st : Still π)
    (rank : ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C}, H.has D → D.RankLaw)
    (vital : H.Vital.{0} l) :
    Border π H where
  still := st
  ripple := by
    intro I U _ y T t z A C _ _ _ _ _ _ _ _ _ D member hr Z σ L hz op b hb
    let r := Terrain.land T t z
    let raw : (Σ i, r.poses A i) → ℝ := fun x => b (L.loc x.2)
    have bd : Airworthy raw := by
      obtain ⟨m,_,bm⟩ := op.honest.sound.bounded hb.mem
      exact ⟨m, fun _ => abs_of_nonneg (hb.nonneg op.honest.no_credit _) ▸ bm _⟩
    apply Current.ripple (t := t)
    intro bank
    have hc := hr.capsule_valid (fun _ => rank member) (H.gears S.chassis) ⊤
    refine ⟨hc, voice raw, fun _ _ => bd.tendsto _, ?_⟩
    intro v one _ a h
    have hot := (vital r _ (fun _ => member) v ⊤ hr hc).1
      ((funext one).symm ▸ tendsto_const_nhds)
    exact (Surface.covers_iUnion.mpr (gate hot hz op.ok hb.mem h)).subdomain
      (bank.subset_inlets r A U)

end OAI.NumberTheory.Langlands.LatticeModifications.Ingress
