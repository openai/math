module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Asphalt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Traffic
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Race and signal
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Profile
variable {R : Roster} {S : Shape R} {A B : R.Alg} {m l : ℕ∞}
namespace Race

lemma token_surj (hl : 0 < l) (a : S.Actor l A) (ha : a.Fits 0) :
    ∃ b : S.Race A, token l b = a := by
  let f : WittVector R.p (R.Coord A) →+* R.Jet l A := JetRing.of
  have hlc : IsLocalHom f := by
    constructor
    intro x hx
    have := hx.map (JetRing.residue hl)
    unfold f at this
    rw [JetRing.residue_of] at this
    exact (WittVector.isUnit_iff_coeff_zero x).mpr this
  choose g hg using fun i => Step.surjective_map_gauge JetRing.of_surjective hlc (a i).2
  have ht : f (R.p : WittVector R.p (R.Coord A)) = R.tag l 0 := by simp [Ground.tag]
  choose v hv using fun (i : R.I) (j : (S.profile i).Panel) =>
    Step.Edge.map_surjective (s := (S.profile i).step j) JetRing.of_surjective hlc ht
      ⟨(a i).1 j,ha i j⟩
  refine ⟨fun i => ⟨v i, g i⟩, ?_⟩
  funext i
  exact Prod.ext (funext fun j => congrArg Subtype.val (hv i j)) (hg i)

lemma pilot_trunc {a b : S.Race A} (h : m ≤ l) (e : token l a = token l b) (i : R.I) :
    Gauge.trunc m (a.pilot i) = Gauge.trunc m (b.pilot i) := by
  replace e := congrArg (Actor.lower h) e
  rw [lower_token,lower_token] at e
  exact congrArg (fun v => (v i).2) e

end Race

lemma core_inj (X : Space R.k) [PerfectRing A R.p] :
    Function.Injective (X.map (core.proj R.p A)) :=
  Function.LeftInverse.injective (g := X.map (inv (core.proj ..))) fun x => by
    rw [← X.map_comp,IsIso.hom_inv_id,X.map_id]

namespace Pilot

def pulse (l : ℕ∞) (g : Pilot R A) : (R.taxi l).arr (R.Coord A) :=
  fun i => isoJet.wjet l (g i)

def signal (l : ℕ∞) (g : Pilot R A) : (R.taxi l).arr A :=
  (R.taxi l).arr.map (core.proj ..) (pulse l g)

lemma pulse_edge (l) (g : Pilot R A) :
    (R.taxi l).Edge (pulse l g) (R.standard.app ()) (R.standard.app ()) :=
  ⟨funext fun _ => isoJet.src_wjet _,funext fun _ => isoJet.tgt_wjet _⟩

lemma edge (l) (g : Pilot R A) :
    (R.taxi l).Edge (signal l g) (R.standard.app ()) (R.standard.app ()) := by
  have h := (pulse_edge l g).map (core.proj ..)
  erw [← R.standard.naturality] at h
  exact h

lemma signal_congr {g h : Pilot R A} (e : ∀ i, Gauge.trunc l (g i) = Gauge.trunc l (h i)) :
    signal l g = signal l h :=
  congrArg ((R.taxi l).arr.map _) (show pulse l g = pulse l h from funext fun i => isoJet.wjet_eq.mpr (e i))

lemma trunc [PerfectRing A R.p] {g h : Pilot R A} (e : signal l g = signal l h) (i : R.I) :
    Gauge.trunc l (g i) = Gauge.trunc l (h i) :=
  isoJet.wjet_eq.mp (congrFun (core_inj _ e) i)

lemma map_signal (l) (f : A ⟶ B) (g : Pilot R A) :
    (R.taxi l).arr.map f (signal l g) = signal l (Pilot.map f g) := by
  rw [signal,signal, ← Space.map_comp,← core.map_proj,Space.map_comp]
  exact congrArg _ (funext fun i => isoJet.map_wjet ..)

lemma short_signal (h : m ≤ l) (g : Pilot R A) :
    (R.short h).arr.app (signal l g) = signal m g := by
  rw [signal,signal,Hom.naturality]
  exact congrArg _ (funext fun i => isoJet.lower_wjet ..)

lemma comp_pulse (g h : Pilot R A) (l) (e) :
    (R.taxi l).comp (pulse l g) (pulse l h) e = pulse l (h*g) := by
  funext i
  change isoJet.follow (isoJet.wjet l (g i)) (isoJet.wjet l (h i)) _ =
    isoJet.wjet l (h i * g i)
  unfold isoJet.wjet; erw [isoJet.follow_pt_eq,map_mul]

lemma comp_signal (g h : Pilot R A) (l) (e) :
    (R.taxi l).comp (signal l g) (signal l h) e = signal l (h*g) := by
  unfold signal
  rw [← comp_pulse _ _ _ ((pulse_edge ..).link (pulse_edge ..)), GD.map_comp]

lemma exists_signal [PerfectRing A R.p] (hl : 0 < l) {j : (R.taxi l).arr A}
    (e : (R.taxi l).Edge j (R.standard.app ()) (R.standard.app ())) :
    ∃ g, signal l g = j := by
  have e' := e.map (inv (core.proj R.p A))
  erw [← R.standard.naturality] at e'
  choose g hg using fun i =>
    isoJet.exists_wjet hl (congrFun e'.src i) (congrFun e'.tgt i)
  have h : pulse l (g : Pilot R A) = (R.taxi l).arr.map (inv (core.proj ..)) j := funext hg
  exact ⟨g,by rw [signal,h, ← Space.map_comp,IsIso.inv_hom_id,Space.map_id]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pilot
