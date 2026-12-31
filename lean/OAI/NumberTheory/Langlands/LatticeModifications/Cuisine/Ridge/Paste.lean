module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Fibre
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Geo
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.Replicate
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paint

/-!
# Literal matching of annual hops along an enlargement

The new panel is obtained from the old one by dyeing via the identity
across equal gears (Dye.pasteDye; arbitrary zero outside). For a flight
built from these panels, the loads are then literally the same. Eventually
the panel words are housed and the matched grabs (hence paths) are twins.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

section
variable {S : Tokens} {σ : Type}

section
variable {B : Bench} {R R' : Graded B.N Grade}
variable (L : Panel R σ Unit)

lemma housed (sub : ∀ j, L.word j ⊆ S) (a) :
    Housed S (deg (L.bag a)) := by
  apply Housed.deg
  intro t ht
  obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp ht
  exact sub j h

lemma pass_dye (cov : R.Covers R' S) {p : ButtonPass R} {q : ButtonPass R'}
    (rep : p.Replicates S q) (j) (d)
    (sub : L.word j ⊆ S) (ok : p _ (L.spark j d)) :
    q _ ((L.dye (pasteDye R R')).spark j d) := by
  obtain ⟨v,h,vok⟩ := rep _ sub _ ok
  have : v = (L.dye (pasteDye R R')).spark j d :=
    spark_unique (h.symm.trans (paste_spark _ (cov.obj (.deg sub))))
  exact this ▸ vok

lemma twin_grab [Finite σ] (cov : R.Covers R' S)
    (sub : ∀ j, L.word j ⊆ S) (a) :
    (L.grab () a).Twin ((L.dye (pasteDye R R')).grab () a) := by
  have := tintLaw
  have e := cov.obj (housed L sub a)
  refine ⟨e, ?_⟩
  erw [← TintLaw.grab L _ S () a (TintLaw.paste cov) sub]
  have h := (ArrowEq.refl (L.grab () a).arr).seq
    (((ArrowEq.refl (aid _)).tensor (paste_arrow _ e)).map B.F)
  simpa using h

end

variable {I : Type} {M : Machine I} {R : M.Revision} {i : I}
variable (L : Panel (M.R i) σ Unit) [Finite σ] [DecidableEq σ]

set_option backward.isDefEq.respectTransparency.types false in
lemma twin_walk (cov : (M.R i).Covers (R i) S)
    (sub : ∀ j, L.word j ⊆ S) (d : M.Mask i) (a b) :
    Car.Twin ((L.rack (fun _ => ())).walk d a b)
      (((L.dye (pasteDye _ _)).rack (M:=M.revise R) (i:=i) (fun _ => ())).walk d a b) := by
  unfold Rack.walk Rack.take
  dsimp only [Rack.pos, Rack.bag, Panel.rack, Panel.dye]
  split_ifs
  · exact (twin_grab L cov sub _).regrade _
  · exact Car.Twin.zero (cov.obj ((housed L sub b).sub (housed L sub a)))

end

open Tide Emission

lemma twin_wl {B : Bench} {R R' : Graded B.N Grade} {p q : Pkt B.N Grade}
    {m : Mat R B.A p q} {n : Mat R' B.A p q} {c}
    (t : Mat.Twin m n) :
    (Mat.wl (.single c) m).Twin (Mat.wl (.single c) n) := by
  rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  dsimp only [Mat.at, Mat.wl, onlyAt]
  rw [dite_eq_left rfl,dite_eq_left rfl]
  exact (t i j).wl _

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m n : S.Records}

lemma couple (h : Collars x U m n)
    {k : ℕ} (a : Vtx k → Batch (x.machine m).N)
    (home : ∀ v, Homes x U m (a v))
    (f : ∀ v w, Edge v w → Tape (x.machine m) (a v) (a w))
    (g : ∀ v w, Edge v w → Tape (x.machine n) (a v) (a w))
    (t : ∀ v w d, TapeClone x U m n (f v w d) (g v w d)) :
    (Bight.rise x U F m G n).Couple ⟨a,f⟩ ⟨a,g⟩ :=
  fun _ =>
    ⟨fun v => climb (h.climbs (home v)), fun _ => .climb _,
     fun v w d => h.square (home v) (home w) (t v w d)⟩

variable {p : x.Buttons} {s : ℕ → ℕ}

public theorem mirror_rise (X : Geo (x.harbor U F m))
    (hx : Primed U p s F m) (hy : Primed U p s G n) (r : Rise U F m G n)
    {q : Policy (x.machine m)} {q' : Policy (x.machine n)}
    (rep : ∀ᶠ i in U.f, (q i).Replicates (m.kit i).tokens (q' i)) :
    Mirror (Bight.rise x U F m G n) q q' := by
  have h := r.collars hx hy
  refine ⟨⟨UFrame.Branch.id U,rfl⟩,(r.follow hy).kits.mono fun _ e => e.1,?_⟩
  intro b l P ok sub v E
  let Q : b.Pumps (x.machine n) l := fun i => (P i).dye (pasteDye _ _)
  refine ⟨Q,⟨ok.words,?_⟩,.of_forall fun _ => rfl,E,?_⟩
  · filter_upwards [ok.ok,h,sub,rep] with i o h s rep a
    exact pass_dye _ h rep a () (s _) (o _)
  · intro t ht
    have home (u) := (vertex_sound X hx.age.choose_spec.nonempty E v ht u).2
    refine couple h _ home _ _ ?_
    intro u w d
    filter_upwards [h,sub] with i h s
    apply twin_wl
    intro _ _
    exact twin_walk (M:=x.machine m) (R:=(x.machine n).R) (P i)
      h s () (stripes _ u) (stripes _ w)

public theorem mirror_rise_years (X : Geo (x.harbor U F m))
    (hx : Primed U p s F m) (hy : Primed U p s G n) (r : Rise U F m G n) :
    Mirror (Bight.rise x U F m G n) (fun i => p i (m i)) (fun i => p i (n i)) := by
  refine mirror_rise X hx hy r ?_
  filter_upwards [hx.stocks,hx.sound,hy.sound,r.larger] with i a h k e
  exact a.replicate _ _ h k e

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
