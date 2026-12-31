module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Realize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StageSplit
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size

/-!
# Kernel splits over a stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

namespace Wires.Frame

variable {B : Stage m} {a : M} {F : W.Frame (m a)} {ok : Allowed W.C}

variable {s : Scores A (m a).R}

/-- Background values are rational. -/
theorem Pure.rat_bg (hp : F.Pure B a ok) (hF : F.Good s)
    {v x} (hx : x ∈ B.bg v) : s.rat (x a) := by
  obtain ⟨u,rfl⟩ := P.exists_word v
  obtain ⟨f,hf⟩ := hF.exists_put u (B.valid hx a)
  rw [← hf, (hF.pres u).rat_iff]
  exact hp.rat ((hp.image _ _).mp ⟨_,hx,hf.symm⟩)

/-- All state values are rational. -/
theorem Pure.rat_state (hp : F.Pure B a ok) (hF : F.Good s)
    (S : B.State) (x : S.R) : s.rat (S.values x a) := by
  obtain ⟨_,hx⟩ := S.cover x
  exact hp.rat_bg hF (Stage.Safe.bg hx)

section agree

variable {d : Model k P} {F : W.Frame d}
  {p : P.Move} {u z : P.Word} {c : Corner u.obj z.obj}
  {R T : Type} {α α' : R → d.R} {β β' : T → d.R}

private theorem agree (hF : F.Sound)
    (ha : Replays Subtype.val d F.put p u z c α α')
    (hb : Replays Subtype.val d F.put p u z c β β') {x y}
    (e : α x = β y) : α' x = β' y := by
  obtain ⟨s,h⟩ := d.cover (α x)
  obtain ⟨t,hu,ht,hsub⟩ := spectator u (s.map p.emb)
  obtain ⟨f,hf⟩ := hF.exists_put (u.pair t hu) (d.mono hsub (d.move_mem p h))
  have hz : Disjoint z.rows t.rows := by
    rw [ht]
    refine Disjoint.mono_right Finset.sdiff_subset ?_
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact ha.fresh j
  rw [ha.replay x t hu hz f hf.symm, hb.replay y t hu hz f (by rw [← e,hf])]

private theorem commute_joint (hF : F.Sound) (rect : F.Rect)
    (ha : Replays Subtype.val d F.put p u z c α α')
    (hb : Replays Subtype.val d F.put p u z c β β')
    (hd : Disjoint u.rows z.rows) (L : Subalgebra k d.R)
    (h : Respects (F.put u c.e) (fun x : L => d.move p x))
    (x y) (hx : α x ∈ L) (hy : β y ∈ L) (hc : Commute (α x) (β y)) :
    Commute (α' x) (β' y) := by
  obtain ⟨γ,hγ⟩ := rect.canReplay hF L.val p u z c hd ha.fresh h
  have c : Commute (⟨_,hx⟩ : L) ⟨_,hy⟩ := Subtype.ext hc
  rw [agree hF ha hγ (y := ⟨_,hx⟩) rfl, agree hF hb hγ (y := ⟨_,hy⟩) rfl]
  exact c.map _

end agree

theorem Pure.stateSplittable' [W.Laws]
    (hp : F.Pure B a ok) (hint : W.ClearRoom) (hF : F.Good s)
    (rect : F.Rect) (rot : F.Rotates) (split : W.KerSplit) :
    F.StateSplittable' B a s := by
  intro S R _ _ ρ b D hc hD hb rat h0 h1
  obtain ⟨c,hJ,hp',blankK,blankQ⟩ := hF.exists_cut split rat h0 h1 D hD hb
    B.color Token.wire (Token.empty m)
    (fun t => (B.full t).ge) (fun i => B.wire i) (fun _ => rfl)
  let p : B.Rows := ⟨c.p.emb,hp'⟩
  have carry := hp.canCarry hint hF rect rot S p
  have h (x : S.R) := c.preserves hF.toSound (hc b x)
  obtain ⟨T,f,hk⟩ := carry _ _ c.B.ker c.valid.ker c.uv c.fresh_v
    (fun i hi _ _ _ => by rw [blankK i hi]; exact id)
    (.inl fun x => (h x).1)
  obtain ⟨U,g,hq⟩ := carry _ _ c.B.quot c.valid.quot c.uw c.fresh_w
    (fun i hi _ _ _ => by rw [blankQ i hi]; exact id)
    (.inr fun x => (h x).2)
  have h' (x : R) := c.preserves hF.toSound ((Commute.all b x).map ρ)
  obtain ⟨σ,hσ⟩ := rect.canReplay hF.toSound ρ c.p _ _ c.B.ker c.uv c.fresh_v
    (.inl fun x => (h' x).1)
  obtain ⟨τ,hτ⟩ := rect.canReplay hF.toSound ρ c.p _ _ c.B.quot c.uw c.fresh_w
    (.inr fun x => (h' x).2)
  let L := Subalgebra.centralizer k {ρ b}
  have mem (x) : x ∈ L ↔ Commute (ρ b) x := by
    simp [L, Subalgebra.mem_centralizer_iff]
    rfl
  have hL (x : L) := c.preserves hF.toSound ((mem x).mp x.2)
  have rr x := (mem _).mpr ((Commute.all b x).map ρ)
  have ss y := (mem _).mpr (hc b y)
  refine ⟨T,U,f,g,σ,τ,c.splits hF.toSound hσ hτ, ?_, ?_, ?_, c.J,c.count,hJ, ?_, ?_⟩
  · exact fun x y => commute_joint hF.toSound rect hσ hk.replays c.uv L
      (.inl fun x => (hL x).1) x y (rr x) (ss y) (hc x y)
  · exact fun x y => commute_joint hF.toSound rect hτ hq.replays c.uw L
      (.inr fun x => (hL x).2) x y (rr x) (ss y) (hc x y)
  · exact fun x y e => ⟨agree hF.toSound hσ hk.replays e, agree hF.toSound hτ hq.replays e⟩
  · intro t hd x hx
    rw [(hk.disjoint hx (c.disjoint t hd)).1, (hq.disjoint hx (c.disjoint t hd)).1, and_self]
    funext n
    exact ((m n).move_congr (q := 1) (Stage.Safe.supp hx n)
      (fun i hi => c.fixes _ (Set.disjoint_left.mp hd hi))).trans ((m n).move_one _)
  · intro t hd x hx
    rw [hσ.disjoint hx (c.disjoint t hd), hτ.disjoint hx (c.disjoint t hd), and_self]
    exact ((m a).move_congr (q := 1) hx
      (fun i hi => c.fixes _ (Set.disjoint_left.mp hd hi))).trans ((m a).move_one _)

theorem Pure.stateSplittable [W.Laws]
    (hp : F.Pure B a ok) (hint : W.ClearRoom) (hF : F.Good s)
    (rect : F.Rect) (rot : F.Rotates) (split : W.KerSplit) :
    F.StateSplittable B a s := by
  intro S b D hD hb h0 h1
  let ρ := (Pi.evalAlgHom k _ a).comp S.values
  obtain ⟨T,U,f,g,σ,τ,sp,_,_,ag,J,c,hJ,fixed,_⟩ :=
    hp.stateSplittable' hint hF rect rot split S ρ b D
      (fun x y => (Commute.all x y).map ρ) hD hb (hp.rat_state hF S b) h0 h1
  have e : ⇑σ = fun x => T.values (f x) a := funext fun x => (ag x x rfl).1
  have e' : ⇑τ = fun x => U.values (g x) a := funext fun x => (ag x x rfl).2
  rw [e,e'] at sp
  exact ⟨T,U,f,g,sp,J,c,hJ,fixed⟩
