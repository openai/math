module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sound

/-!
# Ghost saturation (MT)

Each directed witnessing request can name a slot by encoding the
request in a ghost variable; freeze a domain of slots maximally,
answering all triggered requests whose slots are in the domain.
Compactness gives the maximal domain, necessarily total because one
can always answer a single new request with its predecessors already
frozen. We first assume that one-point extension lemma,
then prove it by a compact projection argument from the finite API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

namespace Ghost

variable {G : Geo finiteKit}

structure Query (G : Geo finiteKit) where
  A : AL
  C : AL
  n : ℕ
  α : Fin n → AL
  ps : ∀ i, Var (α i)
  port : (∀ i, α i) → A
  S : Set (Em G (A.prod C))

namespace Query

variable (q : Query G)

def ghost : Var q.C := .ghost q.A q.C q.ps q.port _ q.S

def slot : Slot := q.ghost.slot

lemma injective_slot : Function.Injective (slot (G := G)) := by
  rintro ⟨A,C,n,α,ps,port,S⟩ ⟨A',C',n',α',ps',port',S'⟩ h
  cases h
  rfl

lemma not_used (s : Set ℕ) : q.slot ∉ used s := by
  rintro ⟨A,x,e,_⟩
  cases e

def input (ω : Ω) : q.A := q.port (fun i => (q.ps i).eval ω)

def output (ω : Ω) : q.A × q.C := (q.input ω, q.ghost.eval ω)

def Live (d : Record G) : Prop :=
  q.S.Nonempty ∧ DirectedOn (· ≤ ·) q.S ∧
    ∀ r ∈ q.S, ∃ v : Em G q.A,
      (grade (A := q.A.lab) (B := q.C.lab) r.state).1 = v.state ∧ d (test v q.input) = 0

def Answered (d : Record G) : Prop :=
  ∀ r ∈ q.S, d (test r q.output) = 0

lemma read_input {s : Set Slot} (h : ∀ i, (q.ps i).slot ∈ s) : ReadsOnly s q.input :=
  (ReadsOnly.pi (F := fun ω i => (q.ps i).eval ω) (fun i => ReadsOnly.eval (h i))).map q.port

lemma read_output {s : Set Slot} (h : ReadsOnly s q.input) (hs : q.slot ∈ s) :
    ReadsOnly s q.output :=
  h.pair (ReadsOnly.eval hs)

end Query

def Frozen (s : Set Slot) (d e : Record G) : Prop :=
  ∀ t : Test G, ReadsOnly s t.f → e t = d t

def OnePoint (G : Geo finiteKit) : Prop :=
  ∀ (s) (d : Record G), Sound d → ∀ q : Query G,
    ReadsOnly s q.input → q.slot ∉ s → q.Live d →
    ∃ e : Record G, Sound e ∧ Frozen s d e ∧ q.Answered e

variable {s t : Set Slot} {d e f : Record G}

lemma Frozen.refl : Frozen s d d := fun _ _ => rfl

lemma Frozen.trans (h : Frozen s d e) (hst : s ⊆ t) (h' : Frozen t e f) : Frozen s d f :=
  fun v hv => (h' v (hv.extend hst)).trans (h v hv)

lemma frozen_closed (s) (d : Record G) : IsClosed {e | Frozen s d e} := by
  simp only [Frozen, ofPred_forall]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ =>
    isClosed_eq (continuous_apply v) continuous_const))

lemma sound_closed : IsClosed {e : Record G | Sound e} := isClosed_closure

lemma live_of_extension (hf : Frozen s d e) (q : Query G) (hq : ReadsOnly s q.input)
    (hl : q.Live e) : q.Live d := by
  refine ⟨hl.1,hl.2.1,fun r hr => ?_⟩
  obtain ⟨v,hv,hz⟩ := hl.2.2 r hr
  exact ⟨v,hv,(hf _ hq).symm.trans hz⟩

structure Stage (G : Geo finiteKit) where
  s : Set Slot
  d : Record G
  sound : Sound d
  ok : ∀ q : Query G, q.slot ∈ s → ReadsOnly s q.input ∧ (q.Live d → q.Answered d)

instance : Preorder (Stage G) where
  le u v := u.s ⊆ v.s ∧ Frozen u.s u.d v.d
  le_refl _ := ⟨Subset.rfl, Frozen.refl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h.1 h'.2⟩

namespace Stage

lemma ok_extension (u : Stage G) (hst : u.s ⊆ t) (hf : Frozen u.s u.d e) (q : Query G)
    (hq : q.slot ∈ u.s) : ReadsOnly t q.input ∧ (q.Live e → q.Answered e) := by
  obtain ⟨hi,ha⟩ := u.ok q hq
  refine ⟨hi.extend hst, fun hl r hr => ?_⟩
  exact (hf _ (q.read_output hi hq)).trans (ha (live_of_extension hf q hi hl) r hr)

lemma chain_bound {c : Set (Stage G)} (hc : IsChain (· ≤ ·) c) (hn : c.Nonempty) :
    BddAbove c := by
  have : Nonempty c := hn.to_subtype
  let file (i : c) := {d : Record G | Sound d ∧ Frozen i.val.s i.val.d d}
  have cl (i) : IsClosed (file i) := sound_closed.inter (frozen_closed ..)
  have sub {i j : c} (h : i.val ≤ j.val) : file j ⊆ file i :=
    fun _ hj => ⟨hj.1,h.2.trans h.1 hj.2⟩
  have dir : Directed (· ⊇ ·) file := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨w,hw,huw,hvw⟩ := hc.directedOn u hu v hv
    exact ⟨⟨w,hw⟩,sub huw,sub hvw⟩
  obtain ⟨e,he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed file dir
    (fun i => ⟨_,i.val.sound,Frozen.refl⟩) (fun i => (cl i).isCompact) cl
  rw [mem_iInter] at he
  let t := ⋃ i : c, i.val.s
  have hs (i : c) : i.val.s ⊆ t := subset_iUnion (fun i : c => i.val.s) i
  refine ⟨⟨t,e,(he (Classical.ofNonempty)).1,?_⟩,
    fun u hu => ⟨hs ⟨u,hu⟩,(he ⟨u,hu⟩).2⟩⟩
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
  exact i.val.ok_extension (hs i) (he i).2 q hi

lemma exists_max (u : Stage G) : ∃ v, u ≤ v ∧ IsMax v := by
  obtain ⟨v,huv,hm⟩ := zorn_le_nonempty₀ univ (by
    intro c _ hc y hy
    obtain ⟨z,hz⟩ := chain_bound hc ⟨y,hy⟩
    exact ⟨z,trivial,hz⟩) u trivial
  exact ⟨v,huv,fun _ => hm.2 trivial⟩

lemma maximal_mem (h : OnePoint G) {u : Stage G} (hm : IsMax u) (i : Slot)
    (hi : ∀ q : Query G, q.slot = i → ReadsOnly u.s q.input) :
    i ∈ u.s := by
  by_contra hn
  have he : ∃ e, Sound e ∧ Frozen u.s u.d e ∧
      ∀ q : Query G, q.slot = i → q.Live e → q.Answered e := by
    by_cases hc : ∃ q : Query G, q.slot = i ∧ q.Live u.d
    · obtain ⟨q,rfl,hq⟩ := hc
      obtain ⟨e,hs,hf,ha⟩ := h u.s u.d u.sound q (hi q rfl) hn hq
      refine ⟨e,hs,hf,fun q' he _ => ?_⟩
      rwa [Query.injective_slot he]
    · exact ⟨u.d,u.sound,Frozen.refl,fun q he hl => (hc ⟨q,he,hl⟩).elim⟩
  obtain ⟨e,hs,hf,ha⟩ := he
  let v : Stage G := {
    s := insert i u.s
    d := e
    sound := hs
    ok := by
      rintro q (he | hq)
      · exact ⟨(hi q he).extend (subset_insert _ _), ha q he⟩
      · exact u.ok_extension (subset_insert _ _) hf q hq
  }
  have huv : u ≤ v := ⟨subset_insert _ _,hf⟩
  exact hn ((hm huv).1 (mem_insert _ _))

lemma maximal_all (h : OnePoint G) {u : Stage G} (hm : IsMax u) : u.s = univ := by
  apply eq_univ_of_forall
  rintro ⟨A,x⟩
  induction x with
  | paid =>
    apply maximal_mem h hm
    intro q he
    cases he
  | ghost _ _ _ _ _ _ ih =>
    apply maximal_mem h hm
    intro q he
    cases he
    exact q.read_input ih

lemma saturated (u : Stage G) (hu : u.s = univ) : Saturated u.d := by
  intro A C f hf S hn hd h
  obtain ⟨n,ps,port,hp,_⟩ := hf.present Slot id (by simp)
  let q : Query G := ⟨A,C,n,fun i => (ps i).1,fun i => (ps i).2,port,S⟩
  have he : q.input = f := funext hp
  subst f
  have ha := (u.ok q (by rw [hu]; trivial)).2 ⟨hn,hd,h⟩
  exact ⟨q.ghost.eval, ReadsOnly.eval (mem_univ _), ha⟩

end Stage

lemma saturate (h : OnePoint G) (hd : Sound d) :
    ∃ e, Sound e ∧ Saturated e ∧ Frozen (used univ) d e := by
  let u : Stage G := ⟨used univ,d,hd,fun q hq => (q.not_used _ hq).elim⟩
  obtain ⟨v,huv,hm⟩ := u.exists_max
  exact ⟨v.d,v.sound,v.saturated (Stage.maximal_all h hm),huv.2⟩


/-! ## One-point extension -/

private def NearPair (s : Set Slot) (u v : Test G) : Set (Record G × Record G) :=
  {p | Sound p.2 ∧ p.2 v = 0 ∧ ∀ w : Test G, ReadsOnly s w.f →
    p.2 w ≤ p.1 w ∧ p.1 w ≤ p.1 u + p.1 u + p.2 w}

private lemma nearPair_closed (s) (u v : Test G) : IsClosed (NearPair s u v) := by
  unfold NearPair
  simp only [ofPred_and, ofPred_forall]
  refine (sound_closed.preimage continuous_snd).inter ?_
  refine (isClosed_eq ((continuous_apply v).comp continuous_snd) continuous_const).inter ?_
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  have a := fun (z : Test G) =>
    (continuous_apply z).comp (continuous_fst (X := Record G) (Y := Record G))
  have b := (continuous_apply w).comp (continuous_snd (Y := Record G) (X := Record G))
  exact (isClosed_le b (a w)).inter (isClosed_le (a w) (((a u).add (a u)).add b))

variable [FiniteAPI G]

private lemma extend_scene (q : Query G) (hq : ReadsOnly s q.input) (hs : q.slot ∉ s)
    (r : Em G (q.A.prod q.C)) (v : Em G q.A)
    (he : (grade (A := q.A.lab) (B := q.C.lab) r.state).1 = v.state) (x : Scene G) :
    x.eval ∈ Prod.fst '' NearPair s (test v q.input) (test r q.output) := by
  classical
  obtain ⟨a,ha⟩ := x.low
  obtain ⟨b,_,hb⟩ := r.capped
  have hx : LowAll x.x (min a b) := fun A f =>
    (sees_low ha A f).mono (Em.c_le_c _ _ (min_le_left ..))
  have hr : Em.c G _ (min a b) ≤ r :=
    (Sees.mono (x := r.state) (r := Em.c G (q.A.prod q.C) b)
      (f := fun x => x) hb.low (Em.c_le_c _ _ (min_le_right ..)))
  let f := q.input ∘ x.draw
  let z := promote v x.x f
  have hz : Improves z x.x := promote_improves v x.x f
  obtain ⟨y,hy,hread,hkeep⟩ := witness (hz.low hx) hr he (promote_sees v hx f)
  let draw (p : x.A × q.C) : Ω := Function.update (x.draw p.1) q.slot p.2
  have eq (p : x.A × q.C) (i) (hi : i ∈ s) : draw p i = x.draw p.1 i :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  let Y : Scene G := ⟨x.A.prod q.C, y, draw, _, hy⟩
  refine ⟨(x.eval,Y.eval), ⟨subset_closure (mem_range_self Y), ?_, ?_⟩, rfl⟩
  · have eo : q.output ∘ draw = fun p => (f p.1, p.2) :=
      funext fun p => Prod.ext (hq.dependsOn (eq p)) (Function.update_self ..)
    apply Scene.eval_eq_zero.mpr
    change Sees r y (q.output ∘ draw)
    rwa [eo]
  · intro w hw
    have ew : w.f ∘ draw = fun p => (w.f ∘ x.draw) p.1 :=
      funext fun p => hw.dependsOn (eq p)
    have wy : Y.error w = miss w.r z (w.f ∘ x.draw) := by
      change miss _ y (w.f ∘ draw) = _
      rw [ew]
      exact hkeep ..
    constructor
    · exact ENNReal.ofReal_le_ofReal (wy.trans_le (hz _ _))
    · have move : dist x.x z ≤ x.error (test v q.input) :=
        (dist_comm ..).trans_le (promote_move ..)
      dsimp only [Scene.eval]
      rw [← ENNReal.ofReal_add (x.error_nonneg _) (x.error_nonneg _),
        ← ENNReal.ofReal_add (add_nonneg (x.error_nonneg _) (x.error_nonneg _)) (Y.error_nonneg _),
        wy]
      refine ENNReal.ofReal_le_ofReal ((miss_le w.r x.x z _).trans ?_)
      rw [two_mul]
      exact add_le_add_left (add_le_add move move) _

private lemma extend_single (hd : Sound d) (q : Query G) (hq : ReadsOnly s q.input)
    (hs : q.slot ∉ s) (hl : q.Live d) (r) (hr : r ∈ q.S) :
    ∃ e, Sound e ∧ Frozen s d e ∧ e (test r q.output) = 0 := by
  obtain ⟨v,hv,h0⟩ := hl.2.2 r hr
  have h : d ∈ Prod.fst '' NearPair s (test v q.input) (test r q.output) :=
    closure_minimal (range_subset_iff.mpr (extend_scene q hq hs r v hv))
      ((nearPair_closed ..).isCompact.image continuous_fst).isClosed hd
  obtain ⟨⟨_,e⟩,⟨he,hr',hw⟩,rfl⟩ := h
  refine ⟨e,he,fun w hread => ?_,hr'⟩
  obtain ⟨lo,hi⟩ := hw w hread
  rw [h0,zero_add,zero_add] at hi
  exact le_antisymm lo hi

theorem onePoint : OnePoint G := by
  intro s d hd q hq hs hl
  have : Nonempty q.S := hl.1.to_subtype
  let file (r : q.S) :=
    {e | Sound e ∧ Frozen s d e ∧ e (test r.val q.output) = 0}
  have cl (r) : IsClosed (file r) :=
    sound_closed.inter ((frozen_closed s d).inter (isClosed_eq (continuous_apply _) continuous_const))
  have sub {r t : q.S} (h : r.val ≤ t.val) : file t ⊆ file r := by
    rintro e ⟨he,hf,hz⟩
    refine ⟨he,hf,he.prove [test t.val q.output] ?_ _ ?_⟩
    · intro u hu
      rwa [List.mem_singleton.mp hu]
    · exact fun x hx => Sees.mono (hx _ List.mem_cons_self) h
  have dir : Directed (· ⊇ ·) file := by
    intro r t
    obtain ⟨u,hu,hr,ht⟩ := hl.2.1 _ r.property _ t.property
    exact ⟨⟨u,hu⟩,sub hr,sub ht⟩
  obtain ⟨e,he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed file dir
    (fun r => extend_single hd q hq hs hl _ r.property) (fun r => (cl r).isCompact) cl
  rw [mem_iInter] at he
  obtain ⟨snd,hf,_⟩ := he Classical.ofNonempty
  exact ⟨e,snd,hf,fun r hr => (he ⟨r,hr⟩).2.2⟩

end Ghost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
