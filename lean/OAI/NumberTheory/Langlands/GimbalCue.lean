module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock
public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Gimbal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Flicker
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-! Right actor compatibility and freshness at skiff vertices. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim
open scoped Ac
open _root_.CategoryTheory DG Filter Bench Thread Supply

variable {I D : Type} {M : Machine I} [AddCommGroup D] {v : Skiff I D} {H : Hedge M}
  (x : v.Trim H) (o : H.Open) {C : Type} [SmallCategory C] {eff : D → Prop}
  {y : (H.grove.seeds eff).Rep C}

local notation "α" X:arg i:arg => Grain.atom (v.grain (N := M.N) (Subtype.val X)) i


lemma carve (r : Rivet y) (X Y : H.thread) (f : Arr X Y) (hf) (V h) :
    y.map ((o.carriage eff).edge (x.row eff o X Y f hf) V) =
      x.ply o y _ _ (right f V) h := by
  refine r.same (.of_forall fun i => ?_)
  change (Ent.ofEq (x := α X i) (y := α Y i) (M.R i) (M.bench i).A
    rfl (f i)).whiskR (V.1 i) = _
  erw [Ent.ofEq, Car.whiskR_regrade, Car.whiskR_pure]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Performance
open scoped Ac
open _root_.CategoryTheory

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (s : Performance D A)


@[expose]
def cruise {a b : A} (g : Mor a b) : (s.actor a).h ⟶ (s.actor b).h where
  app X := (s.action.map (aid (D.triCat.pack X)) g).untri
  naturality X Y f := by
    have h := (s.action.rightAT g).natural (D.triCat.packMor f)
    change s.action.map (D.triCat.packMor f) (aid a) ≫ₐ _ =
      _ ≫ₐ s.action.map (D.triCat.packMor f) (aid b) at h
    rw [s.actor_map, s.actor_map b] at h
    exact h

lemma steer {X Y V W : D.triCat.ac} (a : A)
    (f : Mor X Y) {g : Mor V W}
    {u : IsoA (s.action X a) V} {v : IsoA (s.action Y a) W}
    (h : s.action.map f (aid a) ≫ₐ v.hom = u.hom ≫ₐ g) :
    g.untri ≫ v.inv.untri = u.inv.untri ≫ (s.actor a).h.map f.untri := by
  have e : g ≫ₐ v.inv = u.inv ≫ₐ s.action.map f (aid a) := by
    apply u.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, v.hom_inv, Mor.seq_aid, ← Mor.seq_assoc,
      u.hom_inv, Mor.aid_seq]
  rw [s.actor_map] at e
  exact e

lemma steven {X V W : D.triCat.ac} {a b : A}
    (f : Mor a b) {g : Mor V W}
    {u : IsoA (s.action X a) V} {v : IsoA (s.action X b) W}
    (h : s.action.map (aid X) f ≫ₐ v.hom = u.hom ≫ₐ g) :
    g.untri ≫ v.inv.untri = u.inv.untri ≫ (s.cruise f).app _ := by
  change g ≫ₐ v.inv = u.inv ≫ₐ s.action.map (aid X) f
  apply u.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, v.hom_inv, Mor.seq_aid, ← Mor.seq_assoc,
    u.hom_inv, Mor.aid_seq]

lemma sea {X V Z : D.triCat.ac} {a : A}
    (t : Mor X Z) {g : Mor V Z}
    {u : IsoA (s.action X a) V} {v : Mor (s.action Z a) Z}
    (h : (u.inv ≫ₐ s.action.map t (aid a)) ≫ₐ v = g) :
    u.inv.untri ≫ (s.actor a).h.map t.untri ≫ v.untri = g.untri := by
  erw [s.actor_map, Mor.seq_assoc] at h
  exact h

end OAI.NumberTheory.Langlands.DG.Performance
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {s : Performance (F.venue L m).C A} {b : q.Cue s.action}


variable [Rollout.Tools]

def Waltz.gimbal (h : b.Waltz) (j : b.Jitter) (r : Rivet (F.gen L m))
    {v : Skiff I D} (x : v.Trim F.hedge) :
    x.Gimbal h.op.clear (F.gen L m) (fun V => (s.actor (q.c.via V)).h) where
  lift X V := (b.sit (x.with F.eff X) V).symm.untri
  port X Y f V hf hg := by
    rw [← x.carve h.op.clear r X Y f hf V hg]
    exact s.steer _ _ (h.spin (x.row F.eff h.op.clear X Y f hf) V)
  starboard V W f := by
    refine ⟨_, fun X hf => s.steven _ (h.toPlays.spot (x.with F.eff X) f (h.live _))⟩
  fresh X V Z t := by
    obtain ⟨r₀, hr, p⟩ := j.rest h.toPlays (x.with F.eff X) (h.live _) t V
    refine ⟨_, hr, fun f g sf sg ii hf => ?_⟩
    have hl : Supported F.hedge.region f := sf.mono fun _ h => h.mono sdiff_le
    obtain ⟨u, hu⟩ := p f g sf sg ii hl
    refine ⟨u.untri, ?_⟩
    rw [← x.ply_seq h.op.clear r _ _ _
      (left X f) (Thread.wire (tRUnit X).hom) _
      (hl.mono fun _ h => h.wl _) (.of_forall fun _ => Stored.supports_passive ..) hf
      (.of_forall fun _ => rfl), CategoryTheory.Category.assoc]
    exact s.sea t hu

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
end
end
