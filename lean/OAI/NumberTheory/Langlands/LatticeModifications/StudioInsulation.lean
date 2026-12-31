module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Wedge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Silence
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixExtend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
# Microphones over a plaque

Around a fixed string, one can insulate a broadcast from small-group
motions uniformly *through deeper ranges* than define that neighborhood.
Use uniform denominator extension down-string and along the chain.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Tags.String Tune _root_.Topology Filter

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {d w : ℝ}

lemma vertex_debt {y : C.Tune F.osc} {b : ℤ} (db : y.Denom w b)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (i v) :
    Gauge.Debt F w ((y i).latFrame v) (b + S.fee b) :=
  have go : Pour y y w 0 b :=
    ⟨hb,db.tag,.refl _ _,fun _ _ => .refl ..,fun _ => .refl ..⟩
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  have c : Gauge.Debt F w (y.close i) b := ⟨db.close _,db.inv _⟩
  ((c.frob R.σ).shrink (le_mul_of_one_le_left hw hp.le)).mul (go.trek i v).debt


lemma silence_around (x : C.Strings) (hd : 0 < d) (hw : 0 < w) :
    ∀ᶠ g : R.J in 𝓝 1, ∀ y : C.Strings, (∀ i, Synch d (x i) (y i)) →
      ∀ i, Synch w (y i) (F.shift _ g (y i)) := by
  obtain ⟨a,rfl⟩ := strings_surjective x
  obtain ⟨k,go⟩ := extend_denom (Tune.ofFramed a) w _ (div_pos hd hw)
  let b := max 0 k
  filter_upwards [F.silence w (-(b + S.fee b))] with g mute y near i
  obtain ⟨c,rfl⟩ := strings_surjective y
  have debt : (Tune.ofFramed c).Denom w b := by
    refine Denom.weaken_debt (go _ hw le_rfl (.refl _ _) ?_) le_rfl (le_max_right ..)
    rw [div_mul_cancel₀ _ hw.ne']
    exact fun j => (near j).lat _
  refine ⟨fun v => ?_,fun _ => .refl ..⟩
  have db := vertex_debt debt (le_max_left ..) hw.le i v
  exact mute _ db.1 db.2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene


namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

open Topology.Langlands

open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {L : Patch l}

public theorem soundproof [HaveLocale] (h : L.Fit) : Soundproof h := by
  intro b d hd w hw
  let C := Scene.residual h.shape l.field
  obtain ⟨N,co,quiet⟩ := exists_isCO_le (Scene.silence_around (C:=C)
    (fun | () => note b) hd hw)
  exact ⟨N,co,fun y near _ g => quiet g (fun | () => y) (fun | () => near) ()⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
