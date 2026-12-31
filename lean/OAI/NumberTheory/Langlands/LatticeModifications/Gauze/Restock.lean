module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauze.Tight
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ParAvion
import OAI.NumberTheory.Langlands.LatticeModifications.Station.Belt

/-!
# Settlement after tightening

Install a hub (marking native leg speeds) in a fresh color and reserve
a lane to coin fresh badges at desired widths. The key is that validity on our
word persists after narrowing and restocking. Only the active badges
need satisfy flight conditions.

This gives the input to `MailX`; light and deletion solve the lease.
The restocking is away from the active word so transfers back exactly.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauze

open Supply Terrain Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {A : Badges}
  {D : Daylight S} {j : ℕ} {τ : ℝ} {a : Badge}

section

variable {p : Nat.Primes} {l : S.Scope p} {r : Station I l y}

/-- After tightening and an off-word stock change. -/
private lemma jet (first : First U r A a)
    (slots : A.slots = {j}) (flight : Flight U A r.x r.micro)
    {x : Badge → Chip} (e : ∀ b ∈ A, narrow r.x a b = x b) :
    Jet U x r.lens a A := by
  have ea := e a first.fast.1
  have bronze' : (x a).Bronze := ea ▸ bronze r.x a
  have fast : FastestChip U A x (Function.swap r.micro) a := by
    refine ⟨first.fast.1, fun b hb ne => ?_⟩
    rw [← ea, ← e b hb]
    exact first.fast.2 _ hb ne
  exact {
    flight := {
      big := flight.big
      compare := by
        intro b hb c hc sl ne
        rw [← e b hb, ← e c hc]
        exact flight.compare b hb c hc sl ne
      royal := by
        constructor
        intro z f hf b hb ne
        have hz : z ∈ A.slots := Finset.mem_image.mpr ⟨_, Badges.mem_atSlot.mp hf.1⟩
        rw [slots, Finset.mem_singleton] at hz
        rw [hz, whole slots] at hf hb
        apply (hf.2 _ hb ne).slimmer (flight.big _ hb)
        rw [hf.unique fast, ← ea, narrow, ite_eq_left rfl]
    }
    fast := fast
    mild := by
      rw [← ea]
      exact first.mild
    even := fun i b _ => first.single.equal i b a
    bronze := bronze'
  }

private lemma stock (v : Badge → Chip) (A : Badges) :
    ∃ x : Badge → Chip, Nonempty (Jet.Mint x) ∧ ∀ b ∈ A, v b = x b := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (A.image Badge.lane)
  obtain ⟨x, copious, e⟩ := Copious.reassign v n
  exact ⟨x, Jet.Mint.copious copious,
    fun b hb => (e b (ne_of_mem_of_not_mem (Finset.mem_image_of_mem _ hb) hn)).symm⟩

private lemma slots (A : Badges) : A.face.slots = A.slots := by
  unfold Face.slots Badges.face
  rw [Finset.image_image]
  rfl

variable {T : I → Terrain l y} {t : Terrain l y}
  {v : Badge → Chip} {k : I → MicroLens}
  {f : Fleck (fun i => (T i).venue) j}

private lemma climate (m : D.MornX U (landX T t v k) A f τ) :
    Climate U A.face T t ∧ Fits A.face t := by
  have clim : Climate U A.face T t :=
    { legal := by rw [slots]; exact m.valid.legal
      standard := by rw [slots]; exact m.valid.standard
      chamber := Finset.forall_mem_image.mpr (fun _ hb => m.valid.strict _ hb)
      venue := by rw [slots]; exact m.valid.v
      side := Finset.forall_mem_image.mpr (fun _ hb => m.valid.s.side _ hb)
      colors := Finset.forall_mem_image.mpr (fun _ hb => m.valid.s.color _ hb) }
  have season (z) (hz : z ∈ A.face.slots) : (t.venue.quake z).InSeason := by
    rw [slots, m.slots, Finset.mem_singleton] at hz
    exact hz ▸ m.season
  exact ⟨clim, {
    legal := clim.toLegal
    openQ := fun _ hz => (season _ hz).openQ
    dividedQ := fun _ hz => (season _ hz).divided
  }⟩

end

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Beacon B I} {l : S.Scope o.p}
  {T : I → Terrain l y} {t : Terrain l y}
  {v : Badge → Chip} {k : I → MicroLens}
  {f : Fleck (fun i => (T i).venue) j}

lemma settled (light : o.Light l D) (mail : o.MailX l)
    (m : D.MornX U (landX T t v k) A f τ)
    (first : First U (landX T t v k) A a) :
    ∃ hc, (o.leaseX (tighten (landX T t v k) a) A f).Settled (U := U) hc τ := by
  obtain ⟨z, chamber, spread, speed⟩ := m.native.hubcap o.p.2.pos
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (A.face.image Prod.snd)
  let c : Col := (j,n)
  have own : c.1 ∈ A.face.slots := by rw [slots]; exact m.slot_mem
  have fresh (b) (hb : b ∈ A) : b.col ≠ c :=
    ne_of_mem_of_not_mem (Finset.mem_image_of_mem _ hb)
      (fun w => hn (Finset.mem_image_of_mem _ w))

  let T' i := (T i).peg c z
  let t' := t.peg c z
  obtain ⟨clim, fit⟩ := climate m
  have clim' := clim.peg own chamber spread
  have anchor : Anchored U T' t' A f :=
    ⟨c, rfl, by unfold t'; rw [peg_speed]; exact speed, clim', fit.peg own chamber spread⟩
  obtain ⟨x, ⟨mint⟩, e⟩ := stock (narrow v a) A
  have jet' := jet first m.slots m.valid.flight e

  -- None of the edits affect the limit geometry or aperture.
  have m' : D.MornX U (landX T' t' x k) A f τ :=
    { m with
      valid := clim'.validX (Finset.subset_insert _ _) jet'.flight
      lets := by
        obtain ⟨r, K, R, g, hK, mem, pos, le, bd⟩ := m.lets
        refine ⟨r, K, R, g, hK, fun b hb => ?_, pos, le, ?_⟩
        · change (t.peg c z).colors b.col ∈ _
          rw [peg_color _ _ (fresh b hb)]
          exact mem b hb
        · have sum : ∑ b ∈ A, (x b).width = ∑ b ∈ A, (v b).width :=
            Finset.sum_congr rfl fun b hb => by rw [← e b hb]; rfl
          change τ ≤ D.apertureX _ _ _ x _
          rw [Daylight.apertureX, sum]
          exact bd }
  have belt : (tighten (landX T t v k) a).Belt (landX T' t' x k) A :=
    { chip := e
      side := fun i b hb => ((T i).peg_side z (fresh b hb)).symm
      color := fun i b hb => ((T i).peg_color z (fresh b hb)).symm
      score := fun _ => rfl
      score0 := rfl
      reference := fun _ => rfl
      reference0 := rfl }
  exact (belt.settled o.vox B.gears ⊤ f U τ).mpr
    (light.settled m' rfl (fun _ => rfl) fun u hu =>
      mail anchor m.ordinary m.slots m.native m.firstLight mint jet' u hu.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Gauze
