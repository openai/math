module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Fibre
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CodePair
public import OAI.NumberTheory.Langlands.LatticeModifications.Replicate

/-!
# Manufacturing Strips from matching annual hops

Use the calendar band of rows on which a witness to matching exists;
the strips need not be presented on a larger band. On a good row the new
hop is given as a family, only required to agree with the target eventually
on that row; thus if built by dispatch/replication we can work on this
file's obligations before restrictions to diagonals.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

open Emission Projector

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
variable {I J : Type} {x : Lot K I} {y : Lot K J}
variable {b : x.U.Branch y.U} (P : Projector x y b) {n : ℕ}
variable (φ : Flight x.M n) (ψ : Flight y.M n) {i : I}

/-- Strips mirrored on a common band through all vertices; paths trade. -/
structure Strips : Prop where
  all : ∀ᶠ j in y.U.f, ψ.all j = φ.all (b.base j)
  trades : ∃ u : P.Band, ∃ s : ∀ t, Strip u (φ.load t) (ψ.load t),
    ∀ t w (e : Edge t w), (s t).Trades (s w) (φ.path e.le) (ψ.path e.le)

/-- One row of a matching band of strips. -/
structure Echo (h : P.scope.good i) where
  pkt (t : Vtx n) : (P.scope.foot i h).lens.Pkt Grade
  left (t) : (pkt t).left = φ.load t i
  right (t) : ∀ᶠ j in (b.over i).f, (pkt t).right j = ψ.load t j
  path (t w) (e : Edge t w) : ∃ a c,
    (P.scope.foot i h).grade.MatRel (pkt t) (pkt w) a c ∧
    a ≍ (φ.path e.le).val i (x.v.mask i) ∧
    ∀ᶠ j in (b.over i).f, c j ≍ (ψ.path e.le).val j (y.v.mask j)

variable {P φ ψ}

lemma strips_match (ha : ∀ᶠ j in y.U.f, ψ.all j = φ.all (b.base j))
    (h : ∀ᶠ i in x.U.f, ∃ h : P.scope.good i, Nonempty (Echo P φ ψ h)) :
    Strips P φ ψ := by
  let u : P.Band := ⟨_, fun _ hi => hi.choose, h⟩
  let m (i) (hi : u.atRow i) : Echo P φ ψ (u.good i hi) :=
    Classical.choice hi.choose_spec
  exact ⟨ha, u, fun t => ⟨fun i hi => (m i hi).pkt t,
    fun i hi => (m i hi).left t, fun i hi => (m i hi).right t⟩,
    fun t w e => Eventually.of_forall fun i hi => (m i hi).path t w e⟩

def edgeMat {M : Machine I} (q : Hop M i n) (d : M.Mask i)
    {t w} (e : Edge t w) :
    Mat (M.R i) (M.bench i).A (.single (q.atV t)) (.single (q.atV w)) :=
  fun _ _ => q.walk d e.le

variable (P) (h : P.scope.good i)

section Panel
variable {σ : Type} [Finite σ] [DecidableEq σ]
variable (L : Panel (x.M.R i) σ Unit)
variable (v : ∀ j a, Unit → (y.M.R j).Mover (L.word a))

set_option backward.isDefEq.respectTransparency.types false in
/-- Related grabs for panels give related walks in their racks. -/
lemma related {c : (P.scope.foot i h).lens.Cross _ _}
    (g : ∀ d w, (P.scope.foot i h).grade.CarRel c c
      (L.grab d w) (fun j => (L.peer v j).grab d w))
    (a b : Finset σ) :
    (P.scope.foot i h).grade.CarRel c c
      ((L.rack (fun _ => ())).walk (x.v.mask i) a b)
      (fun j => ((L.peer v j).rack (fun _ => ())).walk (y.v.mask j) a b) := by
  unfold Rack.walk Rack.take
  dsimp only [Rack.pos, Rack.bag, Panel.rack, Panel.peer]
  split_ifs with e
  · exact (g () _).regrade _
  · apply Lens.Grade.zero

lemma echo_panel (g : ∀ a d, (P.scope.foot i h).grade.MoverRel
      (L.spark a d) (fun j => v j a d)) (pos : Vtx n → Finset σ)
    (old : φ.q i = (L.rack (fun _ => ())).hop pos)
    (new : ∀ᶠ j in (b.over i).f, ψ.q j = ((L.peer v j).rack (fun _ => ())).hop pos) :
    Nonempty (Echo P φ ψ h) := by
  obtain ⟨c,r⟩ := L.grab_match _ v g
  let q : Hop x.M i n := (L.rack (fun _ => ())).hop pos
  let q' (j) : Hop y.M j n := ((L.peer v j).rack (fun _ => ())).hop pos
  let a (t) : (P.scope.foot i h).lens.Atom Grade := ⟨q.gain t, _, _, c⟩
  refine ⟨fun t => .single (a t), ?_, ?_, ?_⟩
  · intro t
    change _ = Pkt.single ((φ.q i).atV t)
    rw [old]; rfl
  · intro t
    filter_upwards [new] with j e
    change _ = Pkt.single ((ψ.q j).atV t)
    rw [e]; rfl
  · intro t w e
    refine ⟨edgeMat q (x.v.mask i) e, fun j => edgeMat (q' j) (y.v.mask j) e,
      ?_, ?_, ?_⟩
    · intro _ _
      exact related P h L v r _ _
    · change _ ≍ edgeMat (φ.q i) _ e
      rw [old]; rfl
    · filter_upwards [new] with j eq
      change _ ≍ edgeMat (ψ.q j) _ e
      rw [eq]; rfl

end Panel

/-- Input: flight hopping in the old panels, allowed sparks.
Output: allowed sparks on the same words, for the new machine; any flight
hopping accordingly (and matching the full token set) then matches. -/
lemma relay
    {σ : I → Type} [∀ i, Finite (σ i)] [∀ i, DecidableEq (σ i)]
    (L : ∀ i, Panel (x.M.R i) (σ i) Unit)
    (pos : ∀ i, Vtx n → Finset (σ i))
    (old : ∀ i, φ.q i = ((L i).rack (fun _ => ())).hop (pos i))
    (A : I → Tokens)
    (p : ∀ i, ButtonPass (x.M.R i))
    (q : ∀ j, ButtonPass (y.M.R j))
    (rep : ∀ᶠ i in x.U.f, ∃ h : P.scope.good i,
      (P.scope.foot i h).grade.Replicates (A i) (p i) q)
    (ok : ∀ᶠ i in x.U.f, ∀ a, (L i).word a ⊆ A i ∧ ∀ d, p i _ ((L i).spark a d)) :
    ∃ v : ∀ j a, Unit → (y.M.R j).Mover ((L (b.base j)).word a),
      (∀ᶠ j in y.U.f, ∀ a d, q j _ (v j a d)) ∧
      ∀ ψ : Flight y.M n, (∀ᶠ j in y.U.f, ψ.all j = φ.all (b.base j)) →
        (∀ j, ψ.q j =
          ((Panel.mk _ (v j)).rack (fun _ => ())).hop (pos (b.base j))) →
        Strips P φ ψ := by
  let V (i) := ∀ j a, Unit → (y.M.R j).Mover ((L i).word a)
  have : ∀ i, Nonempty (V i) := fun _ => ⟨fun _ _ _ => ⟨tUnit _, 0⟩⟩
  have step : ∀ᶠ i in x.U.f, ∃ v : V i,
      (∀ᶠ j in (b.over i).f, ∀ a d, q j _ (v j a d)) ∧
      ∃ h : P.scope.good i, ∀ a d, (P.scope.foot i h).grade.MoverRel
        ((L i).spark a d) (fun j => v j a d) := by
    filter_upwards [rep,ok] with i ⟨h,r⟩ g
    choose v m ev using fun a d => r _ (g a).1 _ ((g a).2 d)
    exact ⟨fun j a d => v a d j, eventually_all.mpr fun a => eventually_all.mpr (ev a),
      h,m⟩
  obtain ⟨v,hv⟩ := x.U.eventually_exists.mp step
  refine ⟨fun j => v _ j, ?_, ?_⟩
  · exact (b.assemble (P:=fun i j => ∀ a d, q j _ (v i j a d))).mpr (hv.mono fun _ => And.left)
  · intro ψ ha eq
    apply strips_match ha
    filter_upwards [hv] with i ⟨_,h,r⟩
    refine ⟨h, echo_panel _ h (L i) (v i) r _ (old i) ?_⟩
    filter_upwards [b.back i] with j e
    subst i
    exact eq j


variable {P}

open Tide

lemma Strips.copies (s : Strips P φ ψ) (h : P.Plugged)
    (e : Early x.hedge.st φ) : (Bight.lens h).Copies φ ψ := by
  obtain ⟨u,S,g⟩ := s.trades
  refine ⟨s.all,e,?_⟩
  intro t _ H
  let T := t.strip u
  refine ⟨fun v => ((T.mul (S v)).place h).total (H v),
    fun _ => ⟨_,_,_,rfl⟩, fun v w d => ?_⟩
  exact (((g v w d).wl T).rel h).total (H _) (H _)


public theorem mirror_lens {q : Policy x.M} {q' : Policy y.M} (h : P.Plugged)
    (larger : ∀ᶠ j in y.U.f,
      (x.hedge.st.K (b.base j)).tokens ⊆ (y.hedge.st.K j).tokens)
    (rep : ∀ᶠ i in x.U.f, ∃ h : P.scope.good i,
      (P.scope.foot i h).grade.Replicates (x.hedge.st.K i).tokens (q i) q') :
    Mirror (Bight.lens h) q q' := by
  refine ⟨⟨b,rfl⟩,larger,?_⟩
  intro p r L ok sub _ e
  obtain ⟨v,a,g⟩ := relay (φ := p.wash L) P L (fun i => stripes (p.k (r i)))
    (fun _ => rfl) _ q q' rep (by
      filter_upwards [ok.ok,sub] with i o s k
      exact ⟨s k,fun _ => o k⟩)
  exact ⟨fun j => ⟨_,v j⟩, ⟨fun j => ok.words _,a.mono fun _ a k => a k ()⟩,
    (g _ (.of_forall fun _ => rfl) (fun _ => rfl)).copies h e⟩

variable {S : Theme I} {T : Theme J} {X : Years K S} {Y : Years K T}
variable {U : UFrame I} {V : UFrame J}

public theorem mirror_calendar {b : U.Branch V} {k : Calendar X b Y} {F : Face}
    {m : S.Records} {n : T.Records} {p : X.Buttons} {q : Y.Buttons}
    (e : k.Match m n) (h : (k.harbor F m n).Plugged)
    (rep : ∀ᶠ i in U.f, (k.day i).Replicates (p i) q) :
    Mirror (Bight.lens h) (fun i => p i (m i)) (fun j => q j (n j)) := by
  apply mirror_lens
  · exact e.tray.mono fun j eq => (congrArg (fun t => (Tray.kit t).tokens) eq).ge
  · exact (rep.and e.accepts).mono fun i ⟨r,a⟩ => ⟨a, r _ _ a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
