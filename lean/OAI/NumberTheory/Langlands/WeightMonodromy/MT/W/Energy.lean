module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Purchase
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Grid.Patch
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Crop
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Enlarge

/-!
# Product energy

Visit a wider sample to listen to a patch. Bring back its
intersection with the target window. Join these readings to reach
the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

variable {B : Bank} {R : Type} [CommRing R] [Finite R] {W : Image → Probe B R}

def Cash (fit : Image → Prop) (W : Image → Probe B R) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (C : Plan I J),
    fit C.f → fit C.g → fit C.h → Cross (W C.f) (W C.g) (W C.h)

variable [Basis B] {k : ℕ} {m : Mode} {b w : ℝ}

lemma widen {f} (hf : Frame f) (he : m = .base → EnergyLE f b) :
    ∀ᶠ v in atTop, Fits m v b f := by
  obtain ⟨a,c,h⟩ := hf.support
  exact (eventually_ge_atTop (c-a)).mono fun _ i => ⟨hf, ⟨_,narrow_Icc i,h⟩,he⟩

def Access (k : ℕ) (m : Mode) (w b : ℝ) (W : Image → Probe B R) : Prop :=
  ∀ v : ℝ, ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (r : R →+* S)
    (U : Image → Probe B S) (t : ℝ), max w v ≤ t ∧ Glass B k (Fits m t b) U ∧
      Cash (Fits m t b) U ∧ ∀ f, Fits m w b f →
        Pulls (W f) (U f) r.toAddMonoidHom

lemma multiply [TapAPI B] (G : Glass B k (Fits m w b) W)
    (acc : Access k m w b W) :
    Multiply B (Fits m w b) W := by
  rintro f g h s t hf hg hh ⟨i,hs,ht,e,d,oe,od,c⟩ M x y tx ty rx ry
  obtain ⟨budget,eh,bz⟩ : ∃ z, EnergyLE h z ∧ (m = .base → z = b) := by
    by_cases a : m = .base
    · exact ⟨_, hh.energy a,fun _ => rfl⟩
    obtain ⟨_,_,k⟩ := hh.energy_bound
    exact ⟨_,k,fun j => (a j).elim⟩
  have face := sector_face i
  have x' := tx.mono_ae hs.meas face.meas (.of_forall fun _ u => hs.subset u)
  have y' := ty.mono_ae ht.meas face.meas (.of_forall fun _ u => ht.subset u)
  refine local_cover G hh face.meas ((x'.pair y' face.region).map (fun a => a.1*a.2)) ?_
  filter_upwards [Grid.rich hs ht oe od c eh] with z k hz a n l
  obtain ⟨_,⟨I,J,_,_,_,_,C,p,q,rfl⟩,high⟩ := k hz a n l
  have ct := C.tent_h
  have fr := p.toFrame.of_le ct.sails.continuous.aemeasurable (.of_forall ct.nn)
    (.of_forall C.le)
  refine ⟨C.h,ct.sails.continuous,fr,?_,high⟩
  obtain ⟨v,ev⟩ := eventually_atTop.mp
    ((widen (m := m) (b := b) p.toFrame (fun e => bz e ▸ p.energy)).and
      (widen (m := m) (b := b) q.toFrame (fun e => bz e ▸ q.energy)))
  obtain ⟨S,_,_,r,U,t,wt,G',cash,buy⟩ := acc v
  obtain ⟨le,ge⟩ := max_le_iff.mp wt
  obtain ⟨cf,cg⟩ := ev _ ge
  have ch := cf.of_le fr (.of_forall C.le)
  rw [pulls_iff.mp (buy _ hf),read_pull] at rx
  rw [pulls_iff.mp (buy _ hg),read_pull] at ry
  have X := localize G' cf (hf.mono le le_rfl) hs.meas (tx.map r) rx.2 p.sector
  have Y := localize G' cg (hg.mono le le_rfl) ht.meas (ty.map r) ry.2 q.sector
  have h' := hh.inf fr
  rw [pulls_iff.mp (buy _ h'), read_pull]
  refine ⟨floor_post₂ rx.1 ry.1 (labOf R) (· * ·),?_⟩
  change M.Read (A := labOf S) _ (fun j => r (x j * y j))
  simp only [map_mul]
  exact (cash C cf cg ch M X Y).mono
    (G'.mono (h'.mono le le_rfl) ch (.of_forall fun _ => min_le_right ..))

lemma grow {p : ℕ} [Fact p.Prime] {n} (A : Sample p n) (v : ℝ) :
    ∃ D, A ≤ D ∧ max A.width v ≤ D.width :=
  let ⟨_,x,y⟩ := Sample.large (max A.width v) A.finite
  ⟨_,fun _ h => y _ h,x⟩

lemma cash_base [EmMetricTheorem] {p : ℕ} [Fact p.Prime]
    (H : Hub B p) (A : Node p) (l) :
    Cash (Cap A l) (H.display A l) :=
  fun C => H.buy C

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
