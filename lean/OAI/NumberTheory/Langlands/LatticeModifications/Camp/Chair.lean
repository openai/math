module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stool
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
# Claims seated at the camp

These can be used for the treaty (input `Double`). For `Shares`
it suffices that any two single-slot tests refine with a solution,
e.g. via the camp guide at pitched worlds.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Camp
open _root_.Filter _root_.Topology Notary Tender Supply Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I J : Type} {X : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}]

abbrev claim (p : Camp S X J) {j : ℕ} (F : p.run.Fleck j) (u : ℝ) :
    Claim S X := ⟨p.o,p.l,_,_,p.run,p.limit,F,u⟩

variable {p q : Camp S X J} {U : UFrame I} {A : Badges} {b : Col} {f : Face} {t : Tuner}
  {φ : ∀ i, Broadcast S B (X i) f t} {s : I → Stool p.l} {L : Stave S.aux ℤ}
  {j : ℕ} {F₁ : p.run.Fleck j} {u : ℝ}

omit [VelocityKit] in
lemma glow {D : Daylight S} {z a}
    (h : p.Fair U f) (on : Terrain.On U f A z)
    (m : D.Morn (p.run.during U) p.run.site p.limit (p.run.zoom z) A F₁ a) (hu : u ∈ Set.Ioo 0 a) :
    (p.claim F₁ u).Glow D U z A :=
  ⟨h.works,on.flight,⟨a,m,hu⟩,h.fits.mono on.face⟩

lemma Seated.vibrates (h : p.Seated U L s φ)
    (shaft : insert b A.face ⊆ f) (slot : b.1 = j)
    (hub : F₁.blot.Hub b p.limit)
    (cl : Terrain.Climate (p.run.during U) (insert b A.face) p.run.site p.limit)
    (δ : I → Offset S.n F) (tend : Tendsto δ U.f (𝓝 1))
    (centers : ∀ᶠ k in (p.run.during U).f, F₁.center k =
      some ((s k.1).cut _ p.ready L ((p.run.site k).venue.tag j)))
    (labels : ∀ᶠ i in U.f, (s i).label = F₁.blot.addr (δ i)) :
    (p.claim F₁ u).Vibrates U A b f φ := by
  have e : j ∈ f.slots :=
    slot ▸ Finset.mem_image_of_mem Prod.fst (shaft (Finset.mem_insert_self ..))
  obtain ⟨D,h⟩ := h
  refine ⟨shaft,slot,hub,cl,δ ∘ (p.run.down U),e,D,tend.comp (p.run.down U).tendsto,?_⟩
  filter_upwards [h,U.eventually_bind.mp centers,labels] with i hi c l
  exact ⟨_,hi,c.mono fun _ k => ⟨k,l⟩⟩


lemma Fair.pass_iff (h : p.Fair U f) {z} (on : Terrain.On U f A z) (x) :
    Pass (hike p.run) U A z x ↔ p.run.Wins U p.limit z A x :=
  (h.works.live h.climate on).pass_iff x

lemma shares (hp : p.Fair U f) (hq : q.Fair U f)
    (shaft : insert b A.face ⊆ f)
    (r : Rich (hike p.run) U f)
    (e : Refines (hike p.run) (hike q.run) U f)
    {k} {F₂ : q.run.Fleck k} {v : ℝ} :
    (p.claim F₁ u).Shares U A b (q.claim F₂ v) := by
  intro C z slots _ on
  have on' : Terrain.On U f C z := ⟨on.face.trans shaft,on.flight⟩
  have rate : Rate U f C z := ⟨on',by simp [slots]⟩
  obtain ⟨x,hx⟩ := r _ _ rate
  exact ⟨x,(hp.pass_iff on' _).mp hx, (hq.pass_iff on' _).mp (e _ _ rate _ hx)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Camp
