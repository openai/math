module

public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsFramed
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.CornerFrames
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Actual
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc

/-!
# Actual exchange of tied strings

Across a rattle (slotwise adjacent exchange):
* Tied strings exist uniquely if tags are distinct (not associated).
* The correspondence between strings has depth loss at most a tag
  separation cost; the estimate still holds comparing two nearby tag
  systems.

These claims are on strings of actual lattices, not on dynamical
or model data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange

variable {n p : ℕ} {E K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]
  {P : Profile n E} {t : P.Tip} {π : E ≃ E}
  {c : P.Panel → Tag p K} {d : t.dst.Panel → Tag p K}
  {x : (Tags.ofTag P π c).String} {y : (Tags.ofTag t.dst π d).String}
  {a : TipData n E} (h : t.info = some a)

local notation "C" => Tags.ofTag P π c
local notation "D" => Tags.ofTag t.dst π d

lemma exists_tied [CompleteSpace K] (ag : ∀ k, c k = d (t.panel k))
    (o : ∀ a (h : t.info = some a),
      ¬ Associated (c (.inl (t.fst h))).α (c (.inl (t.snd h))).α) (x : (C).String) :
    ∃ y : (D).String, t.Tied x y := by
  obtain ⟨u,ux⟩ := Tags.Framed.string_surjective x
  have j : ∃ v, t.Joins (C).tag u.data v := by
    cases e : t.info with
    | none => exact Tip.joins_none e ..
    | some b =>
      obtain ⟨_,hs⟩ := exists_separates (o b e)
      obtain ⟨_,_,_,sq⟩ := actualKit.square hs b.rx b.ry
        (u.data.before (.inl (t.snd e)))
      obtain ⟨v,j,-⟩ := Tip.joins_some e (tag := (C).tag) u.data _ sq rfl
      exact ⟨v,j⟩
  have eq (k) : (C).z k = (D).z (t.panel k) :=
    congrArg Tag.z (ag k)
  obtain ⟨v,j⟩ := j
  obtain ⟨w,rfl,cl⟩ := j.framed eq rfl
  rw [← ux]
  exact ⟨_,j.tied eq rfl cl⟩

lemma Tied.span (e : t.Tied x y) (ag : ∀ k, c k = d (t.panel k)) :
    let L := x.lat (t.fst h).castSucc
    let M := y.lat (t.vertex (t.fst h).succ)
    let N := x.lat (t.snd h).succ
    a.y.Modifies (c (.inl (t.snd h))).z L M ∧ a.x.Modifies (c (.inl (t.fst h))).z M N := by
  dsimp only
  rw [ag,ag,
      show t.panel (.inl (t.snd h)) = .inl (t.leg (t.snd h)) from rfl, t.leg_snd,
      show t.panel (.inl (t.fst h)) = .inl (t.leg (t.fst h)) from rfl, t.leg_fst,
      e.lat _ (t.keeps_some h _ |>.mpr (Nat.ne_of_lt (Nat.lt_succ_self _))),
      e.lat _ (t.keeps_some h _ |>.mpr (Nat.succ_ne_self _))]
  have step₁ : t.dst.step (.inl (t.symm.fst (t.symm_some h))) = a.y :=
    t.symm.word_fst _
  have step₂ : t.dst.step (.inl (t.symm.snd (t.symm_some h))) = a.x :=
    t.symm.word_snd _
  rw [← step₁,← step₂]
  exact ⟨y.leg _,y.leg _⟩

lemma vertex_hot_cases {p : t.dst.Vertex → Prop}
    (keeps : ∀ j : P.Vertex, t.Keeps j → p (t.vertex j))
    (mid : ∀ b (h : t.info = some b), p (t.vertex (t.fst h).succ))
    (k) : p k := by
  obtain ⟨j,rfl⟩ := t.vertex.surjective k
  by_cases q : t.Keeps j
  · exact keeps _ q
  unfold Tip.Keeps at q
  push Not at q
  obtain ⟨b,h,v⟩ := q
  rw [show j = (t.fst h).succ from Fin.ext v]
  exact mid _ _

lemma tied_unique [CompleteSpace K] (ag : ∀ k, c k = d (t.panel k))
    (o : ∀ a (h : t.info = some a),
      ¬ Associated (c (.inl (t.fst h))).α (c (.inl (t.snd h))).α)
    {z : (D).String} (e : t.Tied x y) (f : t.Tied x z) : y = z := by
  refine Tags.String.ext (funext ?_) (e.aux.symm.trans f.aux)
  apply vertex_hot_cases
  · intro j k
    exact (e.lat j k).symm.trans (f.lat j k)
  · intro b h
    obtain ⟨_,hs⟩ := exists_separates (o b h)
    obtain ⟨e₁,e₂⟩ := e.span h ag
    obtain ⟨f₁,f₂⟩ := f.span h ag
    exact actualKit.corner_eq hs e₂ (reverse e₁) f₂ (reverse f₁)

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open Profile Exchange

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {F : FieldOver R.toGround}
  {C : Scene S F} {D : Scene r.dst F}
  {x : C.Strings} {y : D.Strings}
  {i : R.I} {a : TipData R.n R.E} (h : (r.tip i).info = some a)

lemma exists_tied (ag : r.Agrees C D) (o : r.Open C) (x : C.Strings) :
    ∃ y : D.Strings, r.Tied x y := by
  suffices ∀ i, ∃ y : (D.tags i).String, (r.tip i).Tied (x i) y from
    ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩
  intro i
  exact Tip.exists_tied (t := r.tip i) (π := R.σ)
    (c := fun j => C.tag ⟨i,j⟩) (d := fun j => D.tag ⟨i,j⟩) (fun k => ag ⟨i,k⟩) (o i) (x i)

lemma Tied.span (e : r.Tied x y) (ag : r.Agrees C D) :
    let t := r.tip i
    let L := (x i).lat (t.fst h).castSucc
    let M := (y i).lat (t.vertex (t.fst h).succ)
    let N := (x i).lat (t.snd h).succ
    a.y.Modifies (C.tag (r.right h)).z L M ∧ a.x.Modifies (C.tag (r.left h)).z M N :=
  Tip.Tied.span h (e i) (fun k => ag ⟨i,k⟩)

lemma tied_unique (ag : r.Agrees C D) (o : r.Open C)
    {z : D.Strings} (e : r.Tied x y) (f : r.Tied x z) : y = z :=
  funext fun i => Tip.tied_unique (t := r.tip i) (π := R.σ)
    (c := fun j => C.tag ⟨i,j⟩) (d := fun j => D.tag ⟨i,j⟩) (fun k => ag ⟨i,k⟩) (o i) (e i) (f i)

variable {C' : Scene S F} {D' : Scene r.dst F}
  {x' : C'.Strings} {y' : D'.Strings} {c d : ℝ}

lemma Tied.corner (e : r.Tied x y) (e' : r.Tied x' y')
    (ag : r.Agrees C D) (ag' : r.Agrees C' D')
    {s : unitBall F.K} (sep : Separates (C.tag (r.left h)) (C.tag (r.right h)) s)
    (hs : -Real.log ‖s‖ < d)
    (lt : (C.tag (r.left h)).α - (C'.tag (r.left h)).α ∈ Tags.integralDepth R.p F.K d)
    (rt : (C.tag (r.right h)).α - (C'.tag (r.right h)).α ∈ Tags.integralDepth R.p F.K d)
    (l : Coset.Close (F.depth d) ((x i).lat ((r.tip i).fst h).castSucc)
      ((x' i).lat ((r.tip i).fst h).castSucc))
    (g : Coset.Close (F.depth d) ((x i).lat ((r.tip i).snd h).succ)
      ((x' i).lat ((r.tip i).snd h).succ)) :
    Coset.Close (F.depth (d - -Real.log ‖s‖))
      ((y i).lat ((r.tip i).vertex ((r.tip i).fst h).succ))
      ((y' i).lat ((r.tip i).vertex ((r.tip i).fst h).succ)) := by
  obtain ⟨e₁,e₂⟩ := e.span h ag
  obtain ⟨e₁',e₂'⟩ := e'.span h ag'
  exact actualKit.corner_perturb sep e₂ (reverse e₁) e₂' (reverse e₁') hs lt rt g l

lemma Tied.crossNear (e : r.Tied x y) (e' : r.Tied x' y')
    (ag : r.Agrees C D) (ag' : r.Agrees C' D')
    (sep : ∀ i a (h : (r.tip i).info = some a),
      ∃ s, Separates (C.tag (r.left h)) (C.tag (r.right h)) s ∧ -Real.log ‖s‖ ≤ c)
    (hc : 0 ≤ c) (hd : c < d) (ht : C.TagsNear C' d)
    (hx : Scene.CrossNear (fun _ _ => d) x x') :
    Scene.CrossNear (fun _ _ => d-c) y y' := by
  constructor
  · intro i
    apply Tip.vertex_hot_cases
    · intro j k
      rw [← (e i).lat _ k, ← (e' i).lat _ k]
      exact (hx.lat i j).mono (F.depth_anti (sub_le_self d hc))
    · intro a h
      obtain ⟨_,hs,hc'⟩ := sep i a h
      exact (e.corner h e' ag ag' hs (hc'.trans_lt hd)
        (ht _) (ht _) (hx.lat i _) (hx.lat i _)).mono
          (F.depth_anti (sub_le_sub_left hc' _))
  · intro i j
    rw [← (e i).aux,← (e' i).aux]
    exact (hx.aux i j).mono (F.depth_anti (sub_le_self d hc))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
