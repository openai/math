/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Branch
public import OAI.NumberTheory.RankCircuits.SQ.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

variable {s : Slot} {M N : Swatch}

section Vertical

/-- Compatibility on one sensor (before spin). -/
theorem carries_ver (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    {A} (ha : z.Cheap A) (hf : ∀ p, k.Remote p → z.FliesV s p (M p) (N p) A) :
    Correction.Carries (z.slot s x M) (k.eye s M) (z.slot s y N) (k.eye s N)
      (z.ver s A) (fun i => k.act s i A) where
  compat i := by
    have p := k.has i
    have h := hf _ (k.distant i)
    refine ⟨_, z.slot_spec_ver hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
    change (k.act s i A).comp (k.tuned s i (M (k.prime i))) =
      (k.tuned s i (N (k.prime i))).comp
        (z.verY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
    rw [hm.canon (k.distant i), hn.canon (k.distant i)] at h ⊢
    exact k.act_tuned hs (z.fliesV_iff.mp h)

theorem compatible_ver (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    {A} (ha : z.Cheap A) (hf : ∀ p, k.Remote p → z.FliesV s p (M p) (N p) A) :
    (k.label s x M).Compatible (k.label s y N) (z.ver s A) := by
  refine ⟨fun i => k.act s i A, fun d => { compat := ?_ }⟩
  intro i
  have p := k.has i
  have h := hf _ (k.distant i)
  refine ⟨_, z.slot_spec_ver hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
  change (k.act s i A).comp (k.tunedAt s d i (M (k.prime i))) =
    (k.tunedAt s d i (N (k.prime i))).comp
      (z.verY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
  rw [hm.canon (k.distant i), hn.canon (k.distant i)] at h ⊢
  exact k.act_tunedAt hs (z.fliesV_iff.mp h) d

/-- Vertical poles agree with raw, for Ready swatches and affordable poles,
provided the vertical matrix flies at the remote primes. -/
theorem slot_pole_ver (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    {A} (ha : z.Cheap A) (hf : ∀ p, k.Remote p → z.FliesV s p (M p) (N p) A)
    (hp : z.r.Mod ((z.slot s x M).pole (z.slot s y N) (z.ver s A))) :
    (k.slot s x M).pole (k.slot s y N) (z.ver s A) =ₐ[z.r.v]
      (z.slot s x M).pole (z.slot s y N) (z.ver s A) :=
  (k.compatible_ver hs x y hm hn ha hf).pole hp

end Vertical

section Branch
variable [PlaceAPI]

theorem compatible_br (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    {A} (ha : z.CheapB A) (hf : ∀ p, k.Remote p → z.FliesB s p (M p) (N p) A) :
    (k.label s x M).Compatible (k.label s y N) (z.br s A) := by
  refine ⟨fun i => k.actBr s i A, fun d => { compat := ?_ }⟩
  intro i
  have p := k.has i
  have h := hf _ (k.distant i)
  refine ⟨_, z.slot_spec_br hs p x y (hm.worn _ p) (hn.worn _ p) ha h, ?_⟩
  change (k.actBr s i A).comp (k.tunedAt s d i (M (k.prime i))) =
    (k.tunedAt s d i (N (k.prime i))).comp
      (z.brY s (k.prime i) (M (k.prime i)) (N (k.prime i)) A)
  rw [hm.canon (k.distant i), hn.canon (k.distant i)] at h ⊢
  exact k.actBr_tunedAt hs h d

/-- Branch poles agree with raw, for Ready swatches and affordable poles,
provided the branch matrix flies at the remote primes. -/
theorem slot_pole_br (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    {A} (ha : z.CheapB A) (hf : ∀ p, k.Remote p → z.FliesB s p (M p) (N p) A)
    (hp : z.r.Mod ((z.slot s x M).pole (z.slot s y N) (z.br s A))) :
    (k.slot s x M).pole (k.slot s y N) (z.br s A) =ₐ[z.r.v]
      (z.slot s x M).pole (z.slot s y N) (z.br s A) :=
  (k.compatible_br hs x y hm hn ha hf).pole hp

end Branch

theorem compatible_id (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N) :
    (k.label s x M).Compatible (k.label s y N) (Hom.id _) := by
  rw [← z.ver_one hs]
  apply k.compatible_ver hs x y hm hn (by trop)
  intro p hp
  rw [hm.canon hp,hn.canon hp]
  exact z.ok_one.flies ..

theorem slot_pole_id (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    (hp : z.r.Mod ((z.slot s x M).pole (z.slot s y N) (Hom.id _))) :
    (k.slot s x M).pole (k.slot s y N) (Hom.id _) =ₐ[z.r.v]
      (z.slot s x M).pole (z.slot s y N) (Hom.id _) :=
  (k.compatible_id hs x y hm hn).pole hp

/-- Fee computation is literally raw. -/
theorem slot_fee (hs : z.Live s) (x) (hm : k.Ready M) (hn : k.Ready N) (U) :
    (k.slot s x N).fee (fun p => z.changeY s p (M p) (N p)) U =
      (z.slot s x N).fee (fun p => z.changeY s p (M p) (N p)) U := by
  let i p := z.changeY s p (M p) (N p)
  change Scale.sumOn k.roof.pays ((z.slot s x N).wear i U) =
    Scale.sumOn z.roof.pays ((z.slot s x N).wear i U)
  apply Scale.sumOn_subset
  · unfold i; legal
  · intro p h; exact ((k.pays_iff p).mp h).1
  intro p hp hmisp
  have h : k.Remote p := by
    by_contra he
    exact hmisp ((k.pays_iff p).mpr ⟨hp,he⟩)
  have e : (i p).range = ⊤ := by
    unfold i; rw [hm.canon h,hn.canon h,z.changeY_self hs hp z.valid_canon]
    rw [Hom.range_eq_top_iff]
    intro _ y
    exact ⟨y,by simp⟩
  rw [Bundle.wear,e]
  exact Sub.leak_top _

theorem slot_shrink (hs : z.Live s) (x) (hm : k.Ready M) (hn : k.Ready N)
    (h : z.Under s M N) :
    (k.slot s x N).Shrink (k.slot s x M)
      (fun p => z.changeY s p (M p) (N p)) := by
  have g := z.slot_shrink hs x hm.worn hn.worn h
  refine ⟨le_rfl,g.legal_i,?_,?_,?_⟩
  · intro p hp
    exact (k.slot_spec_iff ..).mpr (g.spec ((k.pays_iff p).mp hp).1)
  · rtrop only [k.slot_pole_id hs x x hm hn,g.pole_zero]
  · rw [k.slot_fee hs x hm hn]
    rtrop only [k.slot_volume hs x hm,k.slot_volume hs x hn,g.volume]

end OAI.NumberTheory.RankCircuits.SQ.Setup
