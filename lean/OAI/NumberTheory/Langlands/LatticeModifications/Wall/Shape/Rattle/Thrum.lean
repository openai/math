module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Coax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleMap

/-!
# Transferring cold nudge tests along the coax

For any margin, not just a preferred one. We need that the source arc's punctual
Joins solutions remain joined for nudges: this follows since the inputs only varied
in slots not active in any exchange. Therefore we can lift an arrow test actor to the
right, using the punctual existence of actor transport at the reserved precision.
After reduction to special fiber, uniqueness for one level lower gives compatibility
with actual portico map on arrows. The source model in these tests may thus use
*any* slack certificate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Filter

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
  {m : ℕ} {F H : R.Alg}

/-- Agreement where it matters inside Joins. -/
def Heats (r : S.Rattle) (q q' : S.inputs F) : Prop :=
  ∀ i a (h : (r.tip i).info = some a),
    q (r.left h) = q' (r.left h) ∧ q (r.right h) = q' (r.right h)

lemma Exact.heats (ex : r.Exact A.N) (b : ℕ) (t : R.Coord F) (e : S.inputs F) :
    r.Heats (A.T.input.app t) (A.T.nudge A.N b t e) := by
  intro i a h
  unfold Trait.nudge
  rw [(ex _ _ h).1,(ex _ _ h).2]
  simp only [Ground.relaxed, zero_mul, add_zero, and_self]

lemma Spaced.heats {q q' : S.inputs F} (g : r.Spaced q) (eq : r.Heats q q') :
    r.Spaced q' := by
  intro i a h
  rw [← (eq _ _ h).1,← (eq _ _ h).2]
  exact g ..

private lemma lift_error (A : Ordnance S) (t : R.Coord F) {b b' : ℕ} (ge : b' ≤ b)
    (e : S.inputs F) : ∃ e', A.T.nudge A.N b' t e' = A.T.nudge A.N b t e := by
  induction ge generalizing e with
  | refl => exact ⟨_,rfl⟩
  | step _ ih =>
    rw [← Trait.nudge_loss]
    exact ih _

lemma Match.match_error (mb : r.Match A B) (t : R.Coord F) {b b' : ℕ} (ge : b' ≤ b)
    (e : S.inputs F) :
    ∃ e', r.Matches (A.T.nudge A.N b t e) (B.T.nudge B.N b' t e') := by
  obtain ⟨d,eq⟩ := lift_error A t ge e
  rw [← eq]
  exact ⟨_,fun j => (mb.nudge b' t d j).symm⟩

namespace Coax

variable {M : Model (Layer.plain S m) A.T} {c : r.Coax M}
  {k : ℕ∞} {le : k ≤ m} {n : ℕ}

lemma haul_slack {u v : c.U F} {b} (s : M.Slack A.N b)
    {e a h} (eq : s.lift (c.src.app u) e a h = c.src.app v) :
    c.t.app u = c.t.app v ∧
      Haul (A.T.nudge A.N b (c.t.app u) e) (c.x.app u) (c.x.app v) a := by
  have g := (s.over (c.src.app u) e a h).symm
  rw [eq] at g
  have g₁ := congrArg Prod.fst g
  have g₂ := congrArg Prod.snd g
  exact ⟨g₁,h,g₂⟩

variable {u v : c.U F} {q : S.inputs F} {q' : r.dst.inputs F}
  {a : S.Actor m F} (t : c.Tuned B.T k le) (i : n + (1:ℕ∞) ≤ k)
  (room : k + 2 ≤ m)

include t room in
lemma Tuned.cold (g : r.Spaced (A.T.input.app (c.t.app u)))
    (same : c.t.app u = c.t.app v)
    (heat : r.Heats (A.T.input.app (c.t.app u)) q) (mch : r.Matches q q')
    (h : Haul q (c.x.app u) (c.x.app v) a) :
    ∃ a', r.Rivets (Actor.lower le a) a' ∧
      Haul q' ((r.dst.forget le).app (c.y.app u)) ((r.dst.forget le).app (c.y.app v)) a' := by
  have h2 : r.Heats (A.T.input.app (c.t.app v)) q := same ▸ heat
  obtain ⟨a',f,riv,act⟩ := exists_rivets h.fits mch (g.heats heat) room
    ((t.joins u).congr heat) ((t.joins v).congr h2) h.act
  exact ⟨a',riv,f,act⟩

lemma Tuned.actor_match (f : F ⟶ H) {a' : r.dst.Actor k F}
    (riv : r.Rivets (Actor.lower le a) a')
    (haul : Haul q' ((r.dst.forget le).app (c.y.app u)) ((r.dst.forget le).app (c.y.app v)) a')
    (eq : r.dst.inputs.map f q' = B.T.input.app (R.line.map f (c.t.app u)))
    (b : c.g.arr H) (hu : b.left = c.U.map f u) (hv : b.right = c.U.map f v)
    (ha : b.val.actor = Actor.map f a) :
    t.send i b = Actor.map f (Actor.lower (le_self_add.trans i) a') := by
  rw [← Actor.lower_map]
  apply Thrum.send
  constructor
  · rw [ha, Actor.lower_map]
    exact riv.map f
  · rw [hu,hv,c.t.naturality,← eq, c.y.naturality,c.y.naturality,
      (r.dst.forget le).naturality, (r.dst.forget le).naturality]
    exact haul.map f

variable (space : ∀ {F : R.Alg} [IsDomain F] (u : c.U F), M.param.val (c.src.app u) ≠ 0 →
    r.Spaced (A.T.input.app (c.t.app u)))
  (ex : r.Exact A.N) (mb : r.Match A B)

include space ex mb room

lemma Tuned.tests {d d'} (ge : d' ≤ d) (s : M.Slack A.N d) :
    Arch.Tests (t.arch i) s B.N d' := by
  intro F H _ _ _ u v hu f hf ht e a h g
  obtain ⟨same,hx⟩ := haul_slack (c := c) s g
  obtain ⟨e',me⟩ := mb.match_error (c.t.app u) ge e
  obtain ⟨a',riv,hy⟩ := t.cold room (space u hu) same (ex.heats d _ e) me hx
  have ha := hy.lower (le_self_add.trans i)
  rw [r.dst.forget_forget,r.dst.forget_forget] at ha
  change R.line.map f (c.t.app u) = (0 : R.Coord H) at ht
  exact ⟨e',_,ha.fits,Prod.ext same ha.act,t.actor_match i f riv hy <| by
    erw [Trait.map_nudge,ht,Trait.nudge_at_zero,Trait.input_zero]⟩

lemma Tuned.holds (loose : M.Loose A.N) : Arch.Holds (t.arch i) A.N B.N := by
  intro d'
  obtain ⟨b,h⟩ := loose.eventually
  refine (eventually_ge_atTop (max b d')).mono fun d ge => ?_
  obtain ⟨s⟩ := h d ((le_max_left ..).trans ge)
  exact ⟨s,t.tests i room space ex mb ((le_max_right ..).trans ge) s⟩

omit space ex mb room

/-- This is also the only step needed for the arrow-space universal test in
the exact-coax case: transport actors solve the same problem after any pull to rings. -/
lemma tuned_of_arrow
    {M : Model (Layer.plain S m) A.T}
    (c : r.Coax M) (match_ord : r.Match A B)
    (cover : M.param.ZarNear c.src)
    (joins : ∀ {F} (u : c.U F), r.Joins (A.T.input.app (c.t.app u)) (c.x.app u) (c.y.app u))
    (room : k + 2 ≤ m)
    (a : c.g.arr F)
    (gen : ∀ {H} (b : c.g.arr H), ∃ f : F ⟶ H, c.g.arr.map f a = b)
    (sp : r.Spaced (A.T.input.app (c.t.app a.left))) :
    c.Tuned B.T k (le_self_add.trans room) where
  cover := cover
  correspond := match_ord.input
  joins := joins
  sounds b := by
    obtain ⟨f,rfl⟩ := gen b
    have p := c.haulX a
    have j := joins a.right
    rw [← c.base_eq a] at j
    obtain ⟨v,hv,riv,act⟩ :=
      exists_rivets p.fits (match_ord.input _) sp room (joins a.left) j p.act
    have u : c.Thrum B.T (le_self_add.trans room) a v := ⟨riv,hv,act⟩
    exact ⟨_,u.map f⟩

end Coax
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
