module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel
import OAI.NumberTheory.Langlands.LatticeModifications.Rezone

/-!
# Grid frame ticks preserve literal passivity

In particular ticks coming from wheels. This is slightly more than minimal
region support (`uses`): at each selected frame the tick **is** in the
image from passive wires.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply Probe

namespace Bench.Zone

variable {B : Bench} (z : Zone B)
variable {X Y : B.N} {G : Type} [AddCommGroup G] {R : Graded B.N G} {p q r : Pkt B.N G}

private lemma hit_id (X : B.N) :
    z.hit (aid (B.F X)) (aid (B.F X)) := by
  simpa using z.pas (aid X)

private lemma hit_smul (c : ℚ) {f g : B.Arr X Y} (h : z.hit f g) :
    z.hit (c • f) (c • g) := by
  simpa using z.seq (z.pas (c • aid X)) h

private lemma has_id : z.Has (Mat.id R B.A p) (Mat.id R B.A p) := by
  intro i j
  simp only [Mat.at, Mat.id, Mat.rows, onlyAt]
  split
  · subst j
    exact z.ofEq rfl (z.hit_id _)
  · exact z.zero

private lemma has_seq {f f' : Mat R B.A p q} {g g' : Mat R B.A q r}
    (hf : z.Has f f') (hg : z.Has g g') :
    z.Has (f.seq g) (f'.seq g') :=
  fun i k => z.sum fun j => z.ent_seq (hf i j) (hg j k)

end Bench.Zone

namespace PIT

variable {B : Bench} (z : B.Zone) {R : Graded B.N Grade}

private lemma hit_take {J : Type} (F : Rack.Frame R J)
    (h : ∀ a, z.hit (F.grab a).arr (F.grab a).arr)
    (a d) :
    z.hit (F.take a d).arr (F.take a d).arr := by
  unfold Rack.Frame.take
  split
  · exact z.regrade _ (h _)
  · exact z.zero

private lemma has_path {n : ℕ} (F : Grid.Frame R n)
    (h : ∀ a, z.hit (F.rack.grab a).arr (F.rack.grab a).arr)
    (t s v) :
    z.Has (F.path t s v) (F.path t s v) := by
  intro i j
  simp only [Mat.at, Grid.Frame.path]
  split
  · exact z.regrade _ (z.whiskL (hit_take z _ h ..) _)
  · exact z.zero

section

variable {σ : Type} {d : σ → ℕ} {x y : σ → ℚ}

private lemma has_crossList (F : Atlas.Frame R d)
    (h : ∀ i a, z.hit ((F.axis i).rack.grab a).arr ((F.axis i).rack.grab a).arr)
    (m : Monom d x y) (l : List σ) :
    z.Has (F.crossList m l) (F.crossList m l) := by
  induction l with
  | nil =>
    rw [Atlas.Frame.crossList]
    exact z.has_id
  | cons i l ih =>
    rw [Atlas.Frame.crossList]
    exact z.has_seq (ih.wr _) ((has_path z _ (h i) _ _ _).wl _)

private lemma has_arrow [Finite σ] (F : Atlas.Frame R d)
    (h : ∀ i a, z.hit ((F.axis i).rack.grab a).arr ((F.axis i).rack.grab a).arr)
    (f : bundle d x ⟶ bundle d y) :
    z.Has (F.arrow f) (F.arrow f) := by
  induction f using Line.induction with
  | zero =>
    rw [map_zero]
    exact fun _ _ => z.zero
  | add _ _ ix iy =>
    rw [map_add]
    exact fun a b => z.add (ix a b) (iy a b)
  | smul c _ ix =>
    rw [map_smul]
    exact fun a b => z.hit_smul c (ix a b)
  | edge m =>
    rw [Atlas.Frame.arrow_edge]
    exact has_crossList z _ h m _

end

namespace Forge

variable {I σ : Type} [Finite σ] {M : Machine I} {p : σ → Forge M}

/-- Every tick of a wheel is passive, even pointwise and at all masks. -/
public lemma Wheel.arrow_passive (w : Wheel p) (i j) {x y}
    (f : bundle (dims p) x ⟶ bundle (dims p) y) (a b) :
    ∃ g, (M.bench i).F.map g =
      ((((w.atlas.frame i j).arrow f).at a b).arr) :=
  has_arrow (.passive _) _ (fun _ _ => ⟨_, rfl⟩) f a b

end Forge

end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
