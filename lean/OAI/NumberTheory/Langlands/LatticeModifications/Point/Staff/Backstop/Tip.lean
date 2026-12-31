module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Deck.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Undersigned
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Lockstep
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-! Full reserve warranties of both surfaces. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open _root_.Filter _root_.Topology Wall FieldSetup Campaign
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {I : Type} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Beacon B I}
    {l : S.Scope o.p} {s : Study l I} {t : Deck s}
    {R : Record t} {r : Treaty R} {D : Dress} {Y : t.D.Rig}
    [Serre.Available.{0}]

structure Backstop (lck : o.Lockstep l) (t : Deck s) : Prop where
  shines : ∃ c : Census, c.Radiant ∧ c.accept t.k
  shelf : lck.fleet.ShelfLaw l Scope.Quake.Divided
  vital : Fleet.Vital.{0} lck.fleet l

variable {lck : o.Lockstep l} (h : Backstop lck t)

include h

lemma Backstop.tip [WarrantLaw.{0,0}] (ht : t.Ready) (w : s.Wears D) {P : Reserve}
    (sel : P = ⊤ ∨ P = D.reserve)
    (v : Viewport s.U) (width : ∀ i, v.width i = 1) (cap : ℝ) :
    let c := s.r.capsule o.vox B.gears P D.hull
    ∀ valid, PaidTip (t.ward w Y P) (c.dialTone valid v) (s.home D) cap := by
  let := lck.star
  let := lck.window
  have has (i) : lck.fleet.has (o.vox i) := (lck.member i).has
  have live : s.r.Live s.U P D.hull := by
    rcases sel with rfl | rfl
    · apply Station.live_top
    · exact w.live
  rw [← lck.gears]
  intro _ valid
  have shelf := h.shelf s.r o.vox has w.valid (by
    rw [w.hull]
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact .inl s.ordinary) live width valid
  have hot := (h.vital s.r o.vox has v P w.valid valid).1 (by rw [funext width]; exact tendsto_const_nhds)
  obtain ⟨c,rad,acc⟩ := h.shines
  have full := t.full w Y P rad acc ht sel v shelf
    (fun _ matched => hot.vital ((G s w).sees _) matched)
  exact ⟨full.toReady,(t.posts w Y P rad.toShines acc ht).attests t.k ht.fit _,
    full.rich,full.through _⟩

lemma Backstop.sign [WarrantLaw.{0,0}] (ht : t.Ready) :
    r.Undersigned := by
  intro b D P sizes Y e
  obtain ⟨_,piano⟩ := ht.music
  have price : e.chime r.pantry.H = targetH s Y := chime_target s R.X t.k e
  have whole : e.chime (b.whole r.pantry) = (t.ward P.w Y ⊤).L := by
    rw [Buffet.whole, map_smul, price, Deck.L_full, sizes.count, sizes.width]
  have reserve : e.chime (b.reserve r.pantry) = (t.ward P.w Y D.reserve).L := by
    rw [Buffet.reserve, map_smul, price, Deck.L_reserve, ← sizes.count,
      add_sub_cancel_right, sizes.width]
  have sig (p) : r.pantry.σ = (t.ward P.w Y p).σ := (t.σ P.w Y p).symm
  obtain ⟨c,rad,acc⟩ := h.shines
  refine ⟨(t.ward P.w Y ⊤).fee, fun u => ⟨piano.detailed Y,t.k.crop_dim Y,?_,?_,?_⟩,
    (t.posts P.w Y ⊤ rad.toShines acc ht).tends⟩
  · rw [whole, (rfl : r.pantry.σ = 1), one_mul]
    exact t.harvest P.w Y
  · rw [whole, sig ⊤]
    exact h.tip ht P.w (.inl rfl) P.v P.width _ P.hd
  · rw [reserve, sig D.reserve]
    exact h.tip ht P.w (.inr rfl) P.v P.width _ P.he

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
