module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Pools.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull
import OAI.NumberTheory.Langlands.LatticeModifications.TerrainPostmark
import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Actual tenders

Interpret raw concert merge as word multiplication. Relief
and ripeness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Filter Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} [GenericKit.{0}] [VelocityKit.{0}]

abbrev Backdrop.pattern (B : Backdrop) (S : FieldSetup F) :=
  S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤

variable {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

theorem Terrain.rect_mul {a b w : Sigils} (h : CatWords a b w)
    (t : Terrain l y) {Z} (P : t.venue.Pose Z) :
    o.vox.rect t w P = o.sys.map ((B.lib S).mul a b w)
      (o.sys.ten.rect (o.vox.rect t a P) (o.vox.rect t b P)) := by
  symm
  unfold Backdrop.lib
  rw [KitRep.lib_mul _ _ h]
  let e := stack.merge (B.pattern S) h
  let i := B.rep.tensIso (B.Addr S a) (B.Addr S b)
  change o.sys.map (i.hom ≫ₐ (B.rep.gate e).hom) _ = _
  erw [o.sys.map_seq]
  change B.send o.sys e (B.parcel o.sys _ _) = _
  rw [o.parcel_eq]
  exact o.vox.panelCut_merge _ _ _ t.sched P h


namespace Tender

variable {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y} {f : Face}
  {A : Badges} {z : I → Badge → ℕ}

abbrev gathering (o : Outpost B) {l : S.Scope o.p}
    (T : I → Terrain l y) (z : I → Badge → ℕ) : Pools S (fun _ => o.sys) z :=
  fun A i => Terrain.rects o (T i) (lot A z i)

private lemma small (t : Terrain l y) {n} {a w : Sigils} (s : a ⊆ w)
    (P : t.poses w.forget) (p : t.Allows w n P) :
    o.vox.rect t a P ∈ Terrain.rects o t a n := by
  have sub : a.forget.slots ⊆ w.forget.slots :=
    Finset.image_subset_image (Finset.image_subset_image s)
  exact ⟨P.restrict sub,
    ⟨fun i => p.1 ⟨i.1,sub i.2⟩,fun _ hi => p.2 _ (s hi)⟩,
    Terrain.rect_restrict _ _ _ _ sub (fun _ hi =>
      Finset.mem_image_of_mem Badge.slot (Finset.mem_image_of_mem Prod.fst hi))⟩

lemma relief_actual (inc : o.Income l)
    (strong : ∀ w, (B.lib S).Strong w)
    (c : Terrain.Climate U f T t) (fits : Terrain.Fits f t)
    (on : Terrain.On U f A z) :
    (gathering o T z).Relief U A where
  strong := strong
  independent := Eventually.of_forall fun _ => by infer_instance
  split a b _ ne cat n := by
    obtain ⟨C,hC⟩ := (inc c fits (on.sub cat.right) ne).valid.cut_le
    refine ⟨n,C,?_⟩
    filter_upwards [hC] with i hi
    rintro _ ⟨P,p,rfl⟩
    have e := Pools.aligned (z := z) i cat
    refine ⟨_,small _ e.left P p,_,?_, Terrain.rect_mul e _ P⟩
    have g := small (o := o) _ e.right P p
    rw [lot, ← Terrain.inbox_eq o T t] at g
    obtain ⟨x,-,hx⟩ := g
    rw [← hx]
    rw [Terrain.prize_mass] at hi
    exact hi x

lemma supple_actual (inc : o.Income l) (strong : ∀ w, (B.lib S).Strong w)
    (c : Terrain.Climate U f T t) (fits : Terrain.Fits f t) :
    Supple (actual o T) U f := by
  apply Pools.supple (T := T) (t := t) (gathering o T)
    (fun _ _ rate => relief_actual inc strong c fits rate.toOn)
  intro A z rate x
  exact (Terrain.pass_iff o (c.valid rate.toOn) x).trans (Terrain.prize_iff ..)

theorem ripe_actual (inc : o.Income l) (strong : ∀ w, (B.lib S).Strong w)
    (c : Terrain.Climate U f T t) (fits : Terrain.Fits f t) :
    Ripe (actual o T) U f where
  supple := supple_actual inc strong c fits
  rich A z rate := by
    have ne : A.Nonempty :=
      Finset.image_nonempty.mp (Finset.card_pos.mp (rate.single.symm ▸ Nat.one_pos))
    have : U.CI := ⟨_,rate.flight.serial ne⟩
    obtain ⟨up,-⟩ := (Terrain.paid_iff o).mp ((inc c fits rate.toOn ne).paid rate.single)
    have v := c.valid rate.toOn
    obtain ⟨b,hb,p⟩ := Terrain.cap_mass_le o v
    simp_rw [Terrain.prize_unit] at p
    obtain ⟨x,hx⟩ := up.exists_valid (Eventually.of_forall fun _ => Terrain.rects_mono ..)
      (Eventually.of_forall fun _ => Sigils.mass_pos _)
      (Eventually.of_forall fun _ => Terrain.unit_pos ..)
      ⟨b,zero_lt_one.trans_le hb,p⟩ (Eventually.of_forall fun _ => (Sb.rk_bot _).ge)
    exact ⟨x,(Terrain.pass_iff o v _).mpr ((Terrain.prize_iff ..).mpr hx)⟩

variable {X : I → WireSys B.N} {r : Mission.Run X o l y}

lemma pass_actual (h : r.Live U t z A)
    {x : Bid S X (lot A z)} {q} (hq : r.Takes U x q) :
    Pass (hike r) U A z x ↔
      Pass (actual o r.site) (r.during U) A (r.zoom z) q :=
  (h.pass_iff x).trans ((h.wins hq).trans (Terrain.pass_iff o h.valid _).symm)

theorem supple_hike (inc : o.Income l) (strong : ∀ w, (B.lib S).Strong w)
    (h : r.Works U)
    (c : Terrain.Climate (r.during U) f r.site t) (fits : Terrain.Fits f t) :
    Supple (hike r) U f := by
  intro A z rate x hx u hu
  let v (j : r.Log) : (B.script S o.sys).Plan :=
    fun a => (r j.1).lift (u j.1 a) j.2
  have live := h.live c rate.toOn
  have lift := h.takes x
  refine (pass_actual live ?_).mpr
    (supple_actual inc strong c fits A (r.zoom z)
      ⟨⟨rate.face,rate.flight.reindex (r.down U)⟩,rate.single⟩
      _ ((pass_actual live lift).mp hx) v ?_)
  · filter_upwards [h,lift] with i hi xi
    exact (reel_works (S := S) hi).tie xi (u i) (fun j => v ⟨i,j⟩)
      (fun _ _ => hi.lift_rel _)
  · intro a ha ca
    let ua : Bid S X (lot a z) := fun i => u i _
    change Pass (actual o r.site) (r.during U) a (r.zoom z) (r.lifted ua)
    exact (pass_actual (h.live c (rate.toOn.sub ha.1)) (h.takes ua)).mp (hu _ ha ca)

end Tender
end OAI.NumberTheory.Langlands.LatticeModifications
