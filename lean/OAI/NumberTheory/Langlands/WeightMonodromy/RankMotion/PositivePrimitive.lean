module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Generators

/-!
# Positive primitive rank tests

A PP cut is a generated cut in a larger ambient, intersected with
the original ambient (scratch coordinates zero). Its rank is
therefore a difference of two generated ranks: that of the original
and that of its projection on scratch. This form is closed under
joins and meets, and through-graph composition. We prove closure by
a single two-input "zip" identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Ac
open bip

variable {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
variable {D : Ac.{0}} [Abel D] [Measured D]
variable {X Y Z : D}
variable {A : Action L G X} {B : Action L G Y} {C : Action L G Z}

def PP (A : Action L G X) (v : I → L) (η : ℝ) (c : ℝ) (u : (I → G) → Sb X) : Prop :=
  ∃ (Q : D) (H : Action L G Q) (r : (I → G) → Sb (bip X Q)),
    H.amp.scale ≤ c ∧ Generated (A.plus H) v η c r ∧
    ∀ s x, x ∈ u s ↔ pair x 0 ∈ r s

variable {v : I → L} {η : ℝ} {u w : (I → G) → Sb X} {c d : ℝ}

lemma PP.mono (h : PP A v η c u) (hle : c ≤ d) : PP A v η d u := by
  obtain ⟨Q,H,r,h1,h2,h3⟩ := h
  exact ⟨Q,H,r,h1.trans hle,h2.mono hle,h3⟩

lemma Generated.pp (h : Generated A v η c u) (hs : A.amp.scale ≤ c) :
    PP A v η c u := by
  refine ⟨X,A,_,hs,h.push (Wire.id.pair Wire.zero), fun s x => ?_⟩
  simp [Mor.mem_push]

/-- Add the outputs of two PP presentations,
requiring one more linear equation between them. -/
lemma PP.zip {u' o f g f' g'} (hu : PP A v η c u) (hu' : PP B v η d u')
    (hf : Wire A C f) (hg : Wire A C g)
    (hf' : Wire B C f') (hg' : Wire B C g')
    (ho : ∀ s z, z ∈ o s ↔
      ∃ x ∈ u s, ∃ y ∈ u' s, f x + f' y = z ∧ g x + g' y = 0) :
    PP C v η (c+d+C.amp.scale) o := by
  obtain ⟨Q,H,r,sc,gen,eq⟩ := hu
  obtain ⟨Q',H',r',sc',gen',eq'⟩ := hu'
  have hsc : ((H.plus H').plus C).amp.scale ≤ c+d+C.amp.scale :=
    add_le_add (add_le_add sc sc') le_rfl
  have hgen : c+d ≤ c+d+C.amp.scale := le_add_of_nonneg_right C.amp.scale_nonneg
  refine ⟨_, (H.plus H').plus C, _, hsc, Generated.mono (Generated.sup
    (gen.push ((Wire.proj₁.seq hf).pair
      ((Wire.proj₂.pair Wire.zero).pair (Wire.proj₁.seq hg))))
    (gen'.push ((Wire.proj₁.seq hf').pair
      ((Wire.zero.pair Wire.proj₂).pair (Wire.proj₁.seq hg'))))) hgen, fun s z => ?_⟩
  simp only [Sb.mem_sup, Mor.mem_push, ho]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    refine ⟨_, ⟨_, (eq s x).mp hx,rfl⟩, _, ⟨_, (eq' s y).mp hy,rfl⟩, ?_⟩
    simp only [lift_apply, Mor.seq_apply, fst_pair, snd_pair, Mor.zero_apply, add_pair]
    simpa using h
  · rintro ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,h⟩
    simp only [lift_apply, Mor.seq_apply, Mor.zero_apply, add_pair, pair_inj, add_zero,
      zero_add, pair_eq_zero] at h
    rcases h with ⟨h,⟨h1,h2⟩,h'⟩
    refine ⟨_, ?_, _, ?_, h,h'⟩
    · rw [eq, ← h1, pair_eta]; exact hp
    · rw [eq', ← h2, pair_eta]; exact hq

/-- PP or identically top. Adding top as a formal alternative
avoids needing exact patch coverage for absolutely constant cuts. -/
def Expr (A : Action L G X) (v : I → L) (η : ℝ) (c : ℝ) (u : (I → G) → Sb X) : Prop :=
  0 ≤ c ∧ ((∀ s, u s = ⊤) ∨ PP A v η c u)

lemma Expr.mono (h : Expr A v η c u) (hle : c ≤ d) : Expr A v η d u :=
  ⟨h.1.trans hle,h.2.imp id (fun p => p.mono hle)⟩

variable (hs : A.amp.scale = 1)
include hs

lemma Expr.bot : Expr A v η 1 (fun _ => ⊥) :=
  ⟨zero_le_one, .inr (Generated.bot.pp hs.le)⟩

lemma Readable.expr (h : Readable A v η u) : Expr A v η 1 u := by
  rcases h with t | b | p
  · exact ⟨zero_le_one,.inl t⟩
  · rw [funext b]; exact Expr.bot hs
  · exact ⟨zero_le_one,.inr (p.pp hs.le)⟩

namespace Expr

lemma sup (hu : Expr A v η c u) (hw : Expr A v η d w) :
    Expr A v η (c+d+1) (fun s => u s ⊔ w s) := by
  refine ⟨add_nonneg (add_nonneg hu.1 hw.1) zero_le_one, ?_⟩
  rcases hu.2 with t | p
  · left; simp [t]
  rcases hw.2 with t | q
  · left; simp [t]
  right; rw [← hs]
  exact p.zip q Wire.id Wire.zero Wire.id Wire.zero (by simp [Sb.mem_sup])

lemma inf (hu : Expr A v η c u) (hw : Expr A v η d w) :
    Expr A v η (c+d+1) (fun s => u s ⊓ w s) := by
  rcases hu.2 with t | p
  · simp only [t,top_inf_eq]
    exact hw.mono (by linarith [hu.1])
  rcases hw.2 with t | q
  · simp only [t,inf_top_eq]
    exact hu.mono (by linarith [hw.1])
  refine ⟨add_nonneg (add_nonneg hu.1 hw.1) zero_le_one, .inr ?_⟩
  rw [← hs]
  apply p.zip q Wire.id Wire.id Wire.zero Wire.id.neg
  intro s z
  simp only [Mor.aid_apply, Mor.zero_apply, Mor.neg_apply, add_zero, ← sub_eq_add_neg,
    sub_eq_zero]
  exact ⟨fun h => ⟨_,h.1,_,h.2,rfl,rfl⟩, by rintro ⟨_,h,_,h',rfl,rfl⟩; exact ⟨h,h'⟩⟩

lemma move (hu : Expr A v η c u) {e} (he : Route A v e) :
    Expr A v η (c+3) (fun s => (e s).hom.push (u s)) := by
  refine ⟨add_nonneg hu.1 (by norm_num), ?_⟩
  rcases hu.2 with t | p
  · exact .inl (fun s => by simp [t, ((e s).hom_epic).range])
  right
  have ds : (A.plus A).amp.scale ≤ 2 := by
    change A.amp.scale + A.amp.scale ≤ _
    rw [hs]; norm_num
  rw [show c+3 = c+2+A.amp.scale by rw [hs]; ring]
  apply p.zip ((he.graph.mono (by rw [hs]; norm_num)).pp ds)
    Wire.zero Wire.id Wire.proj₂ Wire.proj₁.neg
  intro s z
  simp only [Mor.mem_push, Mor.mem_range, lift_apply, Mor.aid_apply, Mor.zero_apply,
    Mor.neg_apply, zero_add, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,_, ⟨x,rfl⟩, snd_pair ..,(fst_pair ..).symm⟩
  · rintro ⟨x,hx,_,⟨y,rfl⟩,rfl,hxy⟩
    rw [fst_pair] at hxy
    exact ⟨x,hx,by rw [hxy,snd_pair]⟩

lemma finite_sup {α : Type} (S : Finset α) {r : α → (I → G) → Sb X}
    (hr : ∀ t, Expr A v η c (r t)) :
    Expr A v η (S.card*(c+1)+1) (fun s => S.sup (fun t => r t s)) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using (bot (v:=v) hs)
  | @insert i S h ih =>
    simp only [Finset.sup_insert, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    exact ((hr i).sup hs ih).mono (le_of_eq (by ring))

end Expr

omit hs in
lemma pp_rank_diff {u : Sb X} {r : Sb (bip X Y)} (eq : ∀ x, x ∈ u ↔ pair x 0 ∈ r) :
    rk u = rk r - rk (snd.push r) := by
  have e : u = inl.pull r := by ext; rw [eq, Mor.mem_pull, inl_apply]
  rw [e,Sb.rk_eq,Sb.rk_eq,Sb.rk_eq,(len D).sb_pull,
    (short_inl X Y).monic.ker,(short_inl X Y).exact.range,Length.sb_bot, add_zero]
  exact eq_sub_of_add_eq' ((len D).sb_push_add _ _)

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
