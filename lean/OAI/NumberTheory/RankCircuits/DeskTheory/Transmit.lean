module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.DeskTheory.Cap
public import OAI.NumberTheory.RankCircuits.DeskTheory.Marginal
public import OAI.NumberTheory.RankCircuits.W.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {v : FinPlace K} {α β : Type}


lemma hit_join {p : Nat.Primes} {w : World S p α} {F : Frame S}
    {b l r : Band} (hl : l.a = b.a) (hm : l.b = r.a) (hr : r.b = b.b)
    {k : ℕ} {h d : ℝ} {f : α → Ainf p}
    (L : w.Hit (bandLabel F l k) h d f)
    (R : w.Hit (bandLabel F r k) h d f) :
    w.Hit (bandLabel F b k) h d f := by
  change w.M.Clears F (F.slab b) k h d (w.x.wval f)
  intro U c sub t low
  have cut : IsCut U F.H l.b :=
    ⟨c, fun hh => one_ne_zero (α := ℝ) (congrArg (fun x : F.M => x.fst) hh), fun _ => l.pos'.ne'⟩
  rw [← w.M.wact.cut F cut]
  apply W.Deep.add
  · exact L _ cut.left (fun q h => ⟨hl ▸ (sub h.1).1, F.inner_H q ▸ h.2⟩)
      t (fun _ h => low _ h.1)
  · exact R _ cut.flip.left (fun q h => by
      refine ⟨?_, hr ▸ (sub h.1).2⟩
      simpa [hm,F.inner_H] using (show inner ℝ (-F.H) q < -l.b from h.2))
      t (fun _ h => low _ h.1)

variable {c : Ctx P.flow}
variable {d : ℝ} {k : ℕ} {F : Frame S} {w : World S v.1 c.Ω}

lemma probefree (s : Sound c v 0 0 0 w) {l : WLabel S} {f : c.Ω → Ainf v.1}
    (h : w.Hit l 0 d f) : Cap c (some v) 0 0 (.probe d l f) 0 := by
  intro u
  simpa only [tsub_self,Nat.cast_zero,zero_mul] using
    (s.add_probe u d l f 0 0 l.k le_rfl (by simp)
      (by rw [sub_zero]; exact h) (by simpa using h))

lemma probefull (s : Sound c v 0 0 0 w) (hd : 0 ≤ d)
    (F : Frame S) (b : Band) (k : ℕ) (f : c.Ω → Ainf v.1) :
    Cap c (some v) 0 0 (.probe d (bandLabel F b k) f) (k * (b.ell * d)) := by
  intro u
  have h : w.Hit (bandLabel F b k) 0 0 f :=
    World.hit_of_deep (W.deep_nonpos le_rfl) (by simp)
  simpa [bandLabel,F.moment_slab] using
    (s.add_probe u d (bandLabel F b k) f 0 d 0 (Nat.zero_le _)
      (fun _ h => add_nonneg le_rfl (mul_nonneg (b.pos.trans h.1).le hd))
      (fun _ _ _ _ _ => W.deep_empty) (by simpa using h))

variable [Probing P] [Flow.Laws P.flow]

lemma digit_via {t} {r : ℝ} (hd : 0 ≤ d) {f : c.Ω → ℤ}
    {b : Band} (hb : b.a * (v.1.val:ℝ) = b.b)
    (u : Cap c (some v) 0 0 t r)
    (hit : ∀ w, Sound c v 0 t 0 w →
      w.Hit (bandLabel F b k) 0 d (fun a => f a)) :
    Cap c (some v) 0 0 (.exact d (fun a => (f a : ZMod (v.1.val ^ k)))) r := by
  obtain ⟨w,s⟩ := Probing.sound c v 0 t 0 (fun _ => le_rfl)
  rw [← add_zero r]
  refine u.via ?_
  rw [zero_add]
  intro t'
  rw [add_zero]
  exact s.add_digit t' d F b k f hb hd (by rw [sub_zero]; exact hit w s)

def shell (p : Nat.Primes) (a : ℝ) (ha : 0 < a) : Band :=
  ⟨a,a * p.val,ha,
    lt_mul_of_one_lt_right ha (by exact_mod_cast p.prop.one_lt)⟩

lemma shell_ell (p : Nat.Primes) (a : ℝ) (ha : 0 < a) :
    (shell p a ha).ell = Real.log p.val := by
  simp [Band.ell,shell,ha.ne']

lemma digit_full (s : Sound c v 0 0 0 w) (hd : 0 ≤ d) (f : c.Ω → ℤ) :
    Cap c (some v) 0 0 (.exact d (fun a => (f a : ZMod (v.1.val ^ k))))
      (k * (Real.log v.1.val * d)) := by
  let F : Frame S := Classical.ofNonempty
  rw [← shell_ell v.1 1 one_pos]
  refine digit_via (F := F) (b := shell v.1 1 one_pos) hd rfl
    (probefull s hd F _ k (fun a => f a)) ?_
  intro w s
  rw [← sub_zero d]
  exact s.probe (by simp)

lemma digit_save (s : Sound c v 0 0 0 w) (hd : 0 ≤ d) {b : Band}
    (hb : b.b < b.a * (v.1.val:ℝ)) {f : c.Ω → ℤ}
    (h : w.Hit (bandLabel F b k) 0 d (fun a => f a)) :
    Cap c (some v) 0 0 (.exact d (fun a => (f a : ZMod (v.1.val ^ k))))
      (k * ((Real.log v.1.val - b.ell) * d)) := by
  let b' := shell v.1 b.a b.pos
  let r : Band := ⟨b.b, b'.b, b.pos', hb⟩
  rw [← shell_ell v.1 b.a b.pos,
    show b'.ell - b.ell = r.ell by simp [Band.ell_eq,r,b',shell], ← zero_add ((k:ℝ) * _)]
  refine digit_via (F := F) (b := b') hd rfl
    ((probefree s h).add (probefull s hd F r k (fun a => f a))) ?_
  intro w s
  rw [← sub_zero d]
  apply hit_join (b := b') (l := b) (r := r) rfl rfl rfl <;> exact s.probe (by simp)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
