module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox.ChordRequest
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Hangar
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-!
Passing the request-based chord bound to the station. Each year's request depends only
on the year's lens and on data fixed across the years.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands

open Filter _root_.Topology Tags.String FieldSetup

variable {I : Type} {U : UFrame I}

private lemma prep {m : I → Micro} (b : BigMicro U m) (C : ℝ) :
    ∀ᶠ i in U.f, C ≤ (m i).coarse ∧
      (10 * (m i).soot + (m i).soot) * (m i).peak ≤ 1 / (4 * (m i).peak ^ 6) := by
  rw [eventually_and]
  constructor
  · growth unfold [Micro.coarse, Micro.bandwidth] [b.scale]
  · growth unfold [Micro.peak, Micro.nu, Micro.soot] [b.scale]

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] {D : Vox R p C}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {r : Station I l y} {A : Badges}
  [HaveTrajectory] [HaveLocale] [SoftWarpAPI]

private lemma request (hd : D.choir.Valid) (r : Station I l y) (A : Badges)
    (B : ℝ) (m : MicroLens) :
    ∃ (κ : ℝ) (W : Set (Offset S.n F)), W ∈ 𝓝 1 ∧
      ∀ b ∈ A, ∀ u ∈ W, D.Sounding l (r.x b) B (m.micro b) (κ, u) := by
  have h : ∀ᶠ u in requests S, ∀ b ∈ A, D.Sounding l (r.x b) B (m.micro b) u :=
    (eventually_all_finset _).mpr fun _ _ => D.sounding _ _ _ _ hd
  obtain ⟨k, hk, W, hw, H⟩ := mem_prod_iff.mp h
  obtain ⟨κ, hκ⟩ := Filter.nonempty_of_mem hk
  exact ⟨κ, W, hw, fun b hb u hu => H (a := (κ, u)) ⟨hκ, hu⟩ b hb⟩

theorem contact [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}] [FeedbackKit]
    {f : Fleet R p} (rig : f.Rigorous) (has : f.has D) (valid : r.Valid U A) (n : ℕ) :
    ∃ (κ : MicroLens → ℝ) (W : MicroLens → Set (Offset S.n F)),
      (∀ m, W m ∈ 𝓝 1) ∧ ∀ᶠ i in U.f, ∀ H > (0 : ℝ),
      ∀ a b : r.poses A i, r.Allows A n i a → r.Allows A n i b →
      ∀ w : l.Window, (∀ j : A.slots, (b.pair j).label = l.view (a.pair j).label w) →
      (∀ j : A.slots, ∀ s, Synch (κ (r.lens i) * H) ((a.pair j).string s)
        (((r.v i).quake j).shift w.2.1 ((b.pair j).string s))) →
      (∀ d ∈ A, (a.offset d)⁻¹ * w.1 * b.offset d ∈ W (r.lens i)) →
      ∀ d : A, ∀ j,
        let m := r.micro i d
        let T := m.lg^2 * H
        let hd := Finset.mem_image_of_mem Badge.slot d.2
        let Y := D.vibe (a.songs (r.s i) d hd m j)
        let Y' := D.vibe (b.songs (r.s i) d hd m j)
        Y.Taut (r.x d) ∧ Y'.Taut (r.x d) ∧
          dist ((Y.voltage (r.x d)).point T) ((Y'.voltage (r.x d)).point T) ≤
            T / (4 * m.peak ^ 6) := by
  obtain ⟨B, col⟩ := Chisel.colorBound valid
  choose κ W w0 req using request (rig.consistent has).choir r A B
  refine ⟨κ, W, w0, ?_⟩
  obtain ⟨M, song⟩ := Chisel.songBound valid n
  have air : ∀ᶠ i in U.f, ∀ d : A, D.OnAir S.chassis (r.x d) (r.micro i d) :=
    eventually_all.mpr fun d =>
      (tendsto_comap_iff.mpr (valid.flight.big _ d.2)).eventually
        ((FeedbackKit.feedback f rig S.chassis (r.x d)).mono (fun _ h => h has))
  filter_upwards [Chisel.ordered valid, col, song, air,
    eventually_all.mpr (fun d : A => prep (valid.flight.big _ d.2) M)]
    with i cord c s air' p
  intro H hH a b ha hb w hl hs hw d j m T hd Y Y'
  have o := cord _ d.2
  let z : A.slots := ⟨_, hd⟩
  have clr (x : r.poses A i) (hx : r.Allows A n i x) :
      (x.songs (r.s i) d hd m j).Clear := fun row =>
    ⟨l.kinematics.song_sane (x.site _ d hd) (subset_closure o) _ _ _,
      (s _ d.2 x (.inl hx.mark) m j row).mono (p d).1⟩
  have h := @req _ d d.2 _ (hw _ d.2)
  exact h
    (y := (a.pair z).site _) (y' := (b.pair z).site _) (hl z)
    (a := a.offset d) (b := b.offset d) rfl hH (hs z _) o (c _ d.2) j
    (air' d) (clr a ha) (clr b hb) (p d).2

end OAI.NumberTheory.Langlands.LatticeModifications.Station
