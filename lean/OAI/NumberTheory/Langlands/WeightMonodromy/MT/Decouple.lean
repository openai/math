module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Drop
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Approx

/-!
# Decoupling

A near-optimal realization for C, already satisfying L, is heated on
the allocation of L. This makes that allocation hot in the logical
limit, so D can also be read with low error. Grade and extract both
prices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

lemma Tape.value (T : Tape b.slots) (f : T.A → A) :
    ∃ g, ReadsOnly b.slots g ∧ g ∘ T.draw = f := by
  refine ⟨fun ω => f (T.letters.symm (fun i => ω i.val)),
    ⟨_,b.slots_finite,Subset.rfl,?_⟩,?_⟩
  · exact fun _ _ h => congrArg _ (congrArg T.letters.symm (funext fun i => h _ i.property))
  · exact funext fun x => congrArg f (T.letters.symm_apply_apply x)

namespace Cost

/-- Retain all exact readings. -/
def Keeps (s : Set Slot) (x : State G X) (m : X → Ω)
    (y : State G Y) (n : Y → Ω) : Prop :=
  ∀ ⦃A : AL⦄ {r : Em G A} {f : Ω → A}, ReadsOnly s f →
    Sees r x (f ∘ m) → Sees r y (f ∘ n)

lemma Keeps.ready {x : State B.geo X} {m : X → Ω} {T : Tape b.slots} {y : T.Space B}
    (k : Keeps b.slots x m y T.draw) {h} (hx : Ready B b h x m) :
    Ready B b h y T.draw := by
  refine ⟨hx.nonneg,?_,fun t ht => k (rear_reads _ ht) (hx.actual t ht)⟩
  intro A f
  change Sees (Em.c B.geo A 0) y (f : T.A → A)
  obtain ⟨g,hg,e⟩ := T.value f
  rw [← e]
  exact k hg (sees_low hx.low _ _)

lemma Keeps.actual {s} {x : State G X} {y : State G Y} {m : X → Ω} {n : Y → Ω}
    (k : Keeps s x m y n) {Q} (hq : Supported s Q) (hx : Actual x m Q) : Actual y n Q :=
  fun t ht => k (hq.reads _ ht) (hx t ht)

variable {a : Board} {h δ : ℝ}

variable [CostBridge B.geo]

lemma project_heat {T : Tape a.slots} {W : Tape c.slots} {q} (pr : T.Projects W q)
    {x : W.Space B} (hx : Ready B c h x W.draw)
    {r : Em B.geo A} {f : Ω → A} (hf : ReadsOnly a.slots f)
    (se : Sees r x (f ∘ W.draw)) :
    Sees (r.translate h) (heat q x h) (f ∘ W.draw) := by
  rw [pr.comp hf] at se ⊢
  exact CostBridge.heat_warms q hx.nonneg se

lemma project_lit {T : Tape a.slots} {W : Tape c.slots} {q} (pr : T.Projects W q)
    {x : W.Space B} (hx : Ready B c h x W.draw)
    {S} (hs : c.restrict S ≤ a) :
    Lit B S c h (heat q x h) W.draw := by
  intro i hi t A mem
  have ha : ⟨A,Paid.leaf i t A⟩ ∈ a.items := by
    refine hs ⟨mem,?_⟩
    simp [Paid.keys,hi]
  have z := project_heat pr hx (Board.eval_read ha) (sees_low hx.low _ _)
  rwa [Em.translate_c,zero_add] at z

variable [B.OK] [FiniteAPI B.geo] [ShadeJoinAPI B]

lemma extract (hd : 0 ≤ δ) (T : Tape a.slots) (U : Tape b.slots) (W : Tape c.slots)
    (ac : a ≤ c) (bc : b ≤ c) (ds : Disjoint a.slots b.slots)
    {S} (hs : c.restrict S ≤ a)
    {x : W.Space B} (hx : Ready B c h x W.draw) :
    ∃ (y : W.Space B) (l : T.Space B) (r : U.Space B),
      Ready B c h y W.draw ∧ Keeps c.slots x W.draw y W.draw ∧ Lit B S c h y W.draw ∧
      Ready B a h l T.draw ∧ Keeps a.slots x W.draw l T.draw ∧
      Ready B b h r U.draw ∧ Cedes b.slots y W.draw r U.draw ∧
      cost δ l - base B a h δ + (cost δ r - base B b h δ) ≤ cost δ x - base B c h δ := by
  have sa := Board.slots_mono (le_sup_left (a := a) (b := b))
  have sb := Board.slots_mono (le_sup_right (a := a) (b := b))
  let V := T.prod U (Board.slots_sup a b) ds
  obtain ⟨q,pr,f,_,cf,rf⟩ := drop_project (B := B) T V sa
    (T.projects_left U (Board.slots_sup a b) ds) W h h
    (sup_le ac bc)
  let y := heat q x h
  have ky : Keeps c.slots x W.draw y W.draw :=
    fun _ _ _ _ => CostBridge.heat_sees q hx.nonneg
  have hy := ky.ready hx
  let z : State B.geo (T.A.lab.prod U.A.lab) := f y
  obtain ⟨hz,cz⟩ := rf y hy
  have cl := ((cf y).mono sa).trans (T.cedes_fst U (Board.slots_sup a b) ds z)
  have cr := ((cf y).mono sb).trans (T.cedes_snd U (Board.slots_sup a b) ds z)
  have kl : Keeps a.slots x W.draw (warm (grade z).1 (-h)) T.draw :=
    fun _ _ _ hg se => (cl.sees hg (project_heat pr hx hg se)).cool
  refine ⟨y,_,_,hy,ky,project_lit pr hx hs,kl.ready (hx.shrink ac),kl,
    Ready.prod_snd T U ds hz,cr,?_⟩
  specialize cz δ hd
  rw [readLine_fst,base_sup ds] at cz
  rw [sub_add_sub_comm,cost_cool,← bill_zero δ (grade z).2]
  exact (sub_le_sub (bill_grade z _ _ hd) le_rfl).trans
    (cz.trans (sub_le_sub (CostBridge.heat_bill q x hx.nonneg hd) le_rfl))

variable [TransportAPI B] [TapAPI B]
variable {S T V : Set ℕ} {C D L : Ctx B}

lemma decouple (hd : 0 ≤ δ)
    (hC : UsesCtx V C) (hL : UsesCtx S L) (hD : UsesCtx T D) (disj : Disjoint S T)
    (hl : ∀ m, C m → L m) (hr : ∀ m, C m → m.HotOn S → D m) :
    price δ L + price δ D ≤ price δ C := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨P,hp,rfl⟩ := show UsesCtx V C from hC
  obtain ⟨Q,hq,rfl⟩ := hL
  obtain ⟨R,hr',rfl⟩ := hD
  obtain ⟨c,hp,hq,hR⟩ := (hp.eventually_board.and
    (hq.eventually_restrict.and hr'.eventually_restrict)).exists
  have ac := c.restrict_le S
  have bc := c.restrict_le T
  have ds := (used_disjoint disj).mono (c.slots_restrict_used S) (c.slots_restrict_used T)
  let A := (c.restrict S).tape
  let U := (c.restrict T).tape
  obtain ⟨η,hη,fix⟩ := fix_near U hR.finite hd (half_pos he)
  obtain ⟨_,hi,ex⟩ := Export.near_hot hp (hR.mono (Board.slots_mono bc)) hr hη
  have app := approx hd c.tape (hp.union (hq.mono (Board.slots_mono ac))) hC
    (fun m hm => allTests_union.mpr ⟨hm,hl m hm⟩) (half_pos he)
  obtain ⟨H,ex,x,hx,ax,cx⟩ := (ex.and app).exists
  obtain ⟨y,l,r,hy,ky,lit,lh,kl,rh,cr,costs⟩ :=
    extract hd A U c.tape ac bc ds (le_refl (c.restrict S)) hx
  have ay := ky.actual hp (fun t ht => ax t (.inl ht))
  have al := kl.actual hq (fun t ht => ax t (.inr ht))
  obtain ⟨z,hz,az,cz⟩ := fix H r rh (cr.near hR (ex _ _ _ hy lit (ay.near hi.le)))
  refine le_trans (add_le_add (bound hd A hq (fun _ => id) lh al)
    (bound hd U hR (fun _ => id) hz az)) ?_
  linarith only [cx, costs, cz]

lemma indep (hd : 0 ≤ δ)
    (hC : UsesCtx S C) (hD : UsesCtx T D) (disj : Disjoint S T) :
    price δ (fun m => C m ∧ D m) = price δ C + price δ D := by
  refine le_antisymm ?_ (decouple hd (hC.globalize.and hD.globalize) hC hD disj
    (fun _ => And.left) (fun _ h _ => h.2))
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨P,hp,rfl⟩ := show UsesCtx S C from hC
  obtain ⟨Q,hq,rfl⟩ := show UsesCtx T D from hD
  obtain ⟨c,hp,hq⟩ := (hp.eventually_restrict.and hq.eventually_restrict).exists
  have ds := (used_disjoint disj).mono (c.slots_restrict_used S) (c.slots_restrict_used T)
  let A := (c.restrict S).tape
  let U := (c.restrict T).tape
  have app := approx hd A hp hC (fun _ => id) (half_pos he)
  have app' := approx hd U hq hD (fun _ => id) (half_pos he)
  obtain ⟨H,⟨x,hx,ax,cx⟩,y,hy,ay,cy⟩ := (app.and app').exists
  have su := (c.restrict S).slots_sup (c.restrict T)
  refine le_trans (bound hd (A.prod U su ds)
    ((hp.mono (Board.slots_mono le_sup_left)).union (hq.mono (Board.slots_mono le_sup_right)))
    (fun _ => allTests_union.mp) (Ready.prod A U ds hx hy)
    (((A.cedes_left U su ds x y).actual hp ax).union
      ((A.cedes_right U su ds x y).actual hq ay))) ?_
  rw [cost_tens, base_sup ds]
  linarith only [cx,cy]

end Cost
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
