module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Packed
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Mount
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Battery tests

We characterize soundness of an Amplified stock (assuming subquotient generation)
by three passive conditions: all lengths available, matching after battery
amplification, and splitting of epimorphisms likewise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  {S : Store} {B : ChartBook S} {K : PackOn B N}

/-- Every epimorphism splits after battery amplification. -/
def Splits (K : PackOn B N) : Prop :=
  ∀ ⦃X Y⦄ (f : Mor X Y), f.Epic → ∃ i, (K.bat i ◁ₐ f).SplitEpi

namespace Amplified

variable (U : Amplified K) {X Y : N}

/-!
## Opening

We show elementary matching suffices to open a cut:
expose it as passive by attaching, using fresh storage,
a spectator wire equal to the storage battery;
then switch that wire with its stored copy.
-/

/-- Adding a spectator via independently supported isomorphism takes predicates
to their cylinders. -/
private theorem add {r t} {X E : N} {q : Sb (U.w.F X)}
    (hq : U.w.ctrl.Supports r q)
    {e : IsoA (U.w.F (tUnit N)) (U.w.F E)}
    (he : U.w.stored.Supports t e.hom) (hd : Disjoint r t) :
    (U.w.A.addIso e X).hom.push q = U.w.port.cyl E q := by
  have un : (U.w.F.map (tRUnit X).hom).push (U.w.port.cyl (tUnit N) q) = q :=
    U.w.port.ten.cyl_unit q
  let g := U.w.A.wlIso X e
  change (U.w.F.map (tRUnit X).inv ≫ₐ g.hom).push _ = _
  rw [Mor.seq_push]
  have un' : (U.w.F.map (tRUnit X).inv).push q = U.w.port.cyl (tUnit N) q := by
    refine (congrArg _ un.symm).trans ?_
    rw [← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push]
  rw [un']
  refine le_antisymm (U.w.ctrl.apart hq he hd) ?_
  have h : g.inv.push (U.w.port.cyl E q) ≤ U.w.port.cyl (tUnit N) q :=
    U.w.ctrl.apart hq he.inv hd
  have h := g.hom.push_mono h
  rwa [← Mor.seq_push, g.inv_hom, Mor.aid_push] at h

section

variable (i : B.Chart)

local notation "E" => K.bat i
local notation "aug" => AF.seq (tLeft E) U.w.F

/-- Swap an explicit battery with its stored copy. -/
def flipStored : AI aug aug :=
  let v : IsoA (U.w.F E) (U.w.F E) :=
    ⟨_, _, U.asAmp.lever_sq i, U.asAmp.lever_sq i⟩
  ⟨U.w.A.wrIso v, fun f => (U.w.A.wr_natural v.hom f).symm⟩

variable (e : IsoA (U.w.F (tUnit N)) (U.w.F (K.bat i)))

def attach : AI U.w.F aug :=
  let b : AI (tRight E) (tLeft E) := ⟨fun X => tBraid X E, fun f => tBraid_nat f (aid E)⟩
  let r : AI U.w.F ((tRight E).seq U.w.F) := ⟨U.w.A.addIso e, by
    intro X Y f
    change _ = _ ≫ₐ U.w.F.map (f ▷ₐ K.bat i)
    rw [← U.w.A.openR_passive e, Active.openR, IsoA.hom_inv_seq]⟩
  r.trans (b.post U.w.F)

/-- Swap the battery into storage, then contract with `e`. -/
def tucked : AI aug U.w.F :=
  (U.flipStored i).trans (U.attach i e).symm

variable {e} {r : S.Region} (he : U.w.stored.Supports r e.hom)
    (hd : Disjoint (B.loc i) r)

include he hd

theorem tucked_push (p : Sb (E ⊗ₒ X)) :
    ((U.tucked i e).app X).hom.push (U.w.F.sub p) = U.amp.close i p := by
  let a := U.attach i e
  let t := U.flipStored i
  have k : (t.app X).hom.push (U.w.F.sub p) = (a.app X).hom.push (U.amp.close i p) := by
    change _ = ((U.w.A.addIso e X).hom ≫ₐ U.w.F.map (tBraid X E).hom).push _
    rw [← U.base_sub, Mor.seq_push, U.add (U.dances.support i p) he hd]
    exact U.asAmp.lever_close i p
  change ((t.app X).hom ≫ₐ (a.app X).inv).push _ = _
  rw [Mor.seq_push, k, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

/-- A presented arrow *is* its passive presentation when
we make the battery explicit via `tucked`. -/
theorem feed_tucked (f : Mor (E ⊗ₒ X) (E ⊗ₒ Y)) :
    U.feed i f =
      ((U.tucked i e).app X).inv ≫ₐ U.w.F.map f ≫ₐ ((U.tucked i e).app Y).hom := by
  change _ = switch (U.tucked i e) _
  apply U.w.F.graphSb_inj.mp
  rw [U.graph_feed, switch_graph U.scales.exact, U.tucked_push i he hd]

end

/-- Exchange a stored battery for an explicit one, as a natural
identification valid for all cuts. -/
theorem openChart (m : U.MatchesWires) (i) :
    ∃ α : AI ((tLeft (K.bat i)).seq U.w.F) U.w.F,
      ∀ {X} (p : Sb (K.bat i ⊗ₒ X)),
        (α.app X).hom.push (U.w.F.sub p) = U.amp.close i p := by
  have h := (len_tUnit N).trans (U.small i).symm
  obtain ⟨e, he⟩ := m.bank (S.bank_top.sdiff (B.tiny i)) h
  exact ⟨_, fun p => U.tucked_push i he disjoint_sdiff_self_right p⟩

theorem openCut (m : U.MatchesWires) {X} (q : Sb (U.w.F X)) :
    ∃ (Y : N) (g : IsoA (U.w.F X) (U.w.F Y)), ∃ p, g.hom.push q = U.w.F.sub p := by
  obtain ⟨i, p, rfl⟩ := U.full q
  obtain ⟨α, h⟩ := U.openChart m i
  refine ⟨_, (α.app X).symm, p, ?_⟩
  rw [← h, ← Mor.seq_push, IsoA.symm_hom, IsoA.hom_inv, Mor.aid_push]

theorem essSurj (m : U.MatchesWires) (d : U.w.F.SubquotDense) :
    U.w.F.EssSurj := by
  have a := U.scales.exact
  intro Z
  obtain ⟨X, _, j, k, hj, hk⟩ := d Z
  -- The subobject is again in the image.
  obtain ⟨_, g, p, h⟩ := U.openCut m j.range
  let e := (a.map_monic p.incl_monic).iso (hj.seq g.hom_monic)
    (by rw [Mor.range_seq, h]; rfl)
  -- Likewise for any quotient.
  have t := e.hom_epic.seq hk
  obtain ⟨_, l, q, h⟩ := U.openCut m (e.hom ≫ₐ k).ker
  refine ⟨_, ⟨(l.hom_epic.seq (a.map_epic q.proj_epic)).iso t ?_⟩⟩
  rw [Mor.ker_seq, ← a.sub_ker, q.ker_proj, ← h, l.hom_monic.pull_push]

/-! ## Reading off passive conditions -/

theorem matches_iff : Matches K ↔ U.MatchesWires := by
  refine ⟨U.matchesWires_of_matches, fun m X Y h => ?_⟩
  obtain ⟨e⟩ := m h
  obtain ⟨i, f, hf⟩ := U.exists_feed e.hom
  have a : (U.feed i f).IsIso := hf.symm ▸ e.hom_isIso
  have b : f.IsIso := by
    rw [(len_faithful _).isIso_iff, U.rank_feed, U.length, U.length] at a
    rwa [(len_faithful _).isIso_iff, len_tObj, len_tObj, U.small i, one_mul, one_mul]
  exact ⟨i, ⟨b.iso⟩⟩

theorem split_iff (f : Mor X Y) :
    (∃ i, (K.bat i ◁ₐ f).SplitEpi) ↔ (U.w.F.map f).SplitEpi := by
  constructor
  · rintro ⟨i, g, hg⟩
    refine ⟨U.feed i g, ?_⟩
    rw [← U.feed_passive i, ← U.feed_seq, hg, U.feed_id]
  · rintro ⟨t, ht⟩
    obtain ⟨i, g, rfl⟩ := U.exists_feed t
    refine ⟨i, g, U.feed_injective i ?_⟩
    rw [U.feed_seq, U.feed_passive, U.feed_id]
    exact ht

theorem matches_sound [U.w.Sound] : Matches K :=
  U.matches_iff.mpr U.matchesWires_of_sound

theorem splits_sound [U.w.Sound] : Splits K :=
  fun _ _ _ hf => (U.split_iff _).mpr (Stock.Sound.split _ (U.scales.exact.map_epic hf))

/-! ## Criterion -/

private theorem split_epic (m : U.MatchesWires) (s : Splits K)
    {Z} (f : Mor (U.w.F X) Z) (hf : f.Epic) : f.SplitEpi := by
  obtain ⟨Y, g, p, h⟩ := U.openCut m f.ker
  obtain ⟨t, ht⟩ := (U.split_iff _).mp (s _ p.proj_epic)
  have a := U.scales.exact
  have hq := g.hom_epic.seq (a.map_epic p.proj_epic)
  have k : f.ker = (g.hom ≫ₐ U.w.F.map p.proj).ker := by
    rw [Mor.ker_seq, ← a.sub_ker, p.ker_proj, ← h, g.hom_monic.pull_push]
  refine ⟨(hf.iso hq k).hom ≫ₐ t ≫ₐ g.inv, (hf.iso hq k).hom_monic.cancel.mp ?_⟩
  simp only [Mor.seq_assoc, Mor.Epic.iso_hom, IsoA.inv_hom_seq, ht, Mor.seq_aid, Mor.aid_seq]

theorem sound_iff (d : U.w.F.SubquotDense) :
    U.w.Sound ↔ AllLengths N ∧ Matches K ∧ Splits K := by
  refine ⟨fun _ => ⟨U.allLengths, U.matches_sound, U.splits_sound⟩, ?_⟩
  rintro ⟨l, m, s⟩
  have m := U.matchesWires_of_matches m
  have i := U.essSurj m d
  refine ⟨U.unit, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨X, h⟩ := l.exists_len r hr
    exact ⟨X, (U.rank _).trans h⟩
  · intro X Y h
    obtain ⟨_, ⟨e⟩⟩ := i X
    obtain ⟨_, ⟨e'⟩⟩ := i Y
    rw [← (len _).iso e, ← (len _).iso e', U.length, U.length] at h
    obtain ⟨g⟩ := m h
    exact ⟨e.symm.trans (g.trans e')⟩
  · intro X Y f hf
    obtain ⟨_, ⟨e⟩⟩ := i X
    obtain ⟨t, ht⟩ := U.split_epic m s _ (e.hom_epic.seq hf)
    exact ⟨t ≫ₐ e.hom, by rw [Mor.seq_assoc, ht]⟩

end Amplified

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
