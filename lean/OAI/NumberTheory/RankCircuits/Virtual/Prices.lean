module

public import OAI.NumberTheory.RankCircuits.Virtual.Pool
public import OAI.NumberTheory.RankCircuits.Virtual.Mix

/-!
# Products, interpolation and more price rules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip
variable {K α β : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p}
  {C : Config.Costs S K}
  {ts : Multiset (Test S (Cp p) α)} {us : Multiset (Test S (Cp p) β)}
  {c : Config S K α} {d : Config S K β}
  {t : Tape S (Cp p) α} {u : Tape S (Cp p) β}

section
omit [NumberField K]

lemma valid_add (hc : Valid c ts) {a : Config S K α} (ha : a.Good) : Valid (c+a) ts :=
  ⟨hc.config.add ha,fun b m => all_imp (hc.held b m) (fun _ h => h.add)⟩

lemma pull_member (hc : Valid c ts) (f : β → α) {b} (hb : b ∈ ts.map (ATest.pull f)) :
    b.Held (Config.pull f c) := by
  obtain ⟨b,m,rfl⟩ := Multiset.mem_map.mp hb
  change (b.word.map f).All _
  rw [Word.all_map]
  exact all_imp (hc.held b m) fun _ h => h.pull f

lemma valid_prod (hc : Valid c ts) (hd : Valid d us) :
    Valid (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) := by
  refine ⟨hc.config.prod hd.config,fun _ m => ?_⟩
  rcases Multiset.mem_add.mp m with h | h
  · exact all_imp (pull_member hc _ h) (fun _ g => g.add)
  · exact all_imp (pull_member hd _ h) (fun _ g => g.add_left)
end

namespace Pool
variable (P : Pool C v) [Finite α] [Nonempty α] [Finite β] [Nonempty β]

lemma pull (hc : Valid c ts) (e : β ≃ α) :
    P.price (Config.pull e c) (ts.map (ATest.pull e)) = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape ⟨hc.config.pull e.injective,fun _ => pull_member hc e⟩ hc
    (j.copy e.surjective) j (fun E => E.pull hc.config.good e)

lemma prod (hc : Valid c ts) (hd : Valid d us) :
    P.price (c.prod d) (ts.map (ATest.pull Prod.fst) + us.map (ATest.pull Prod.snd)) =
      P.price c ts + P.price d us := by
  obtain ⟨t,j⟩ := implement v ts
  obtain ⟨u,k,g⟩ := implement_fresh v us (used_fin t)
  have f : Function.Surjective (@Prod.fst α β) := fun a => ⟨(a,Classical.ofNonempty),rfl⟩
  have s : Function.Surjective (@Prod.snd α β) := fun b => ⟨(Classical.ofNonempty,b),rfl⟩
  have m := (j.copy f).add (k.copy s) (by rwa [Apart,used_copy f,used_copy s])
  rw [price,price,price, ← P.E.add]
  apply congrArg _
  funext i
  apply EReal.coe_injective
  rw [← P.cost m (valid_prod hc hd)]
  exact (P.eng i).prod hc.config.good hd.config.good g _ _ (P.cost j hc i) (P.cost k hd i)

lemma mono (hc : Valid c ts) {d : Config S K α} {us} (hd : Valid (c+d) (ts+us)) :
    P.price c ts ≤ P.price (c+d) (ts+us) := by
  obtain ⟨t,j⟩ := implement v ts
  obtain ⟨u,k,g⟩ := implement_fresh v us (used_fin t)
  rw [← add_zero (P.price _ (ts+us))]
  apply P.le_tape hc hd j (j.add k g)
  intro E
  rw [EReal.coe_zero,add_zero]
  have gd := (Config.good_add.mp hd.config.good).2
  exact (E.mono hc.config.good gd).trans (k.mono (W:=j.site E (valid_add hc gd)) g
    (fun _ m => hd.held _ (Multiset.mem_add.mpr (.inr m))))

lemma convex (hc : Valid c ts)
    {d e : Config S K α} {us ws} (hd : Valid d us) (he : Valid e ws)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hm : Config.Mix x c d e) (hw : ATest.Mix x ts us ws) :
    P.price e ws ≤ (1-x)*P.price c ts + x*P.price d us := by
  obtain ⟨t,u,w,j,k,l,g,-⟩ := mix_impl v hw finite_empty
  rw [price,price,price,← P.E.const_mul,← P.E.const_mul,← P.E.add]
  refine P.E.mono (P.info he).1
    (((P.info hc).1.const_mul _).add ((P.info hd).1.const_mul _)) fun i => ?_
  rw [← EReal.coe_le_coe_iff,← P.cost l he]
  exact (P.eng i).convex hc.config.good hd.config.good he.config.good hx hm g _ _
    (P.cost j hc i) (P.cost k hd i)

lemma free (hc : Valid c ts) {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    P.price (c + Config.record x f) ts = P.price c ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape (valid_add hc Config.good_record) hc j j
    (fun E => E.free hc.config.good h)

lemma move {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} {f : α → B}
    (hx : Valid (c + Config.record x f) ts) (hy : Valid (c + Config.record y f) ts) :
    P.price (c + Config.record y f) ts ≤ P.price (c + Config.record x f) ts + d * Config.rangeLog f := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape hy hx j j (fun E => E.move (Config.good_add.mp hx.config.good).1 h f)

lemma copy (hc : Valid c ts) (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    P.price (c + ∑ x ∈ r, Config.record (F.site x) f) ts ≤
      P.price c ts + (gwidth r - gwidth s) * Config.rangeLog f := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.le_tape (valid_add hc (by simp)) hc j j
    (fun E => E.copy hc.config.good F hs hr h)

lemma mask_zero (hc : Valid c ts) (b f x) :
    P.price (c + Config.mask b f x 0) ts = P.price (c + Config.record (S.core x) f) ts := by
  obtain ⟨t,j⟩ := implement v ts
  exact P.eq_tape (valid_add hc (by simp)) (valid_add hc Config.good_record) j j
    (fun E => E.mask_zero hc.config.good b f x)

end Pool
end OAI.NumberTheory.RankCircuits.Virtual
