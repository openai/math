module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Placed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep

/-!
# Existence and separation of placements
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Drift

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Tray

variable {q : l.Quake} {s : Bool} {h : Neutral l.perm (q.profile s).word}
  {r : Tray l (yaw q s h)}

lemma exists_placed_from (hc : q.Complete) {d} (hd : 0 < d) (x : r.ι → q.String s)
    (hx : ∀ i, Tags.String.Synch d (x i) (radio (r.root i))) :
    ∃ P : r.ι → SeedPatch q s, r.Placed P d ∧
      ∀ i, (P i).root.center.string s = x i := by
  choose y hy using fun i => (hc s).surjective (⟨x i, (r.foot i).base⟩ : q.Site s)
  have he (i) : (y i).string s = x i := congrArg (·.string) (hy i)
  refine ⟨fun i => ⟨(y i).loupe _,(r.foot i).mask⟩,
    ⟨hd, fun i => ?_, fun i => ?_⟩, he⟩
  · change Plaque.Geo.Foot.mk (y i).label _ = _
    rw [show (y i).label = _ from congrArg (·.label) (hy i)]
  · change Tags.String.Synch d ((y i).string s) _
    rw [he]
    exact hx _


lemma exists_placed (r : Tray l (yaw q s h)) (hc : q.Complete) {d} (hd : 0 < d)
    (near : TagSynch d q.tag (fun _ => Tag.residual _ _)) :
    ∃ P : r.ι → SeedPatch q s, r.Placed P d := by
  let C := Scene.residual (yaw q s h) l.field
  let D := q.scene s h
  have hn : D.TagsNear C d := fun _ => near _
  choose x hx using fun i => Scene.exists_rep D ((r.root i).radio l.field)
  obtain ⟨P,hP,-⟩ := exists_placed_from (r := r) hc hd (fun i => x i ())
    (fun i => by
      have t := (hx i _ hn.symm).symm
      exact ⟨t.lat (),t.aux ()⟩)
  exact ⟨_,hP⟩


lemma Placed.distinct {P : r.ι → SeedPatch q s} {d} (hP : r.Placed P d)
    {A V} (sp : r.Spaced A V) (ha : (A : Set (yaw q s h).Coast).Pairwise Shape.Coast.Apart) :
    SeedPatch.Distinct P V := by
  have e (i) : l.field.station ((P i).root.center.string s) = r.root i () :=
    ((Wall.FieldOver.station_eq (F := l.field)).mpr ⟨_,hP.pos,hP.synch i⟩).trans
      (l.field.station_radio (r.root i ()))
  intro i g hg j b hb w hw com red
  have eq : l.ground.traj w.2.1⁻¹ (r.root i ()) = r.root j () := by
    erw [← e, ← e, ← l.field.station_shift]
    obtain ⟨_,pos,k,k'⟩ := red
    exact Wall.FieldOver.station_eq.mpr ⟨_,pos,k,k'⟩
  have same : r.root i = r.root j := by
    by_contra ne
    exact ha (sp.mem i) (sp.mem j) ne (fun _ => w.2.1⁻¹) (funext fun x => by cases x; exact eq)
  rw [hP.mask] at hg hb
  refine sp.spaced i g hg j b hb same w hw (inv_mem_iff.mp ?_) ?_
  · rw [← same] at eq
    exact eq
  rw [← hP.addr, ← hP.addr]
  exact com.1

end Tray
end Drift
end OAI.NumberTheory.Langlands.LatticeModifications

