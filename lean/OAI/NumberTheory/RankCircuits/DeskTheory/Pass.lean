module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Session
public import OAI.NumberTheory.RankCircuits.W.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

section
variable {p : Nat.Primes}

def Pass (N : Word S (Cp p) α → ℝ) (l : WLabel S) (h d : ℝ) (f : α → Ainf p) :=
  ∀ j, l.Ready p j h d → ∀ n < l.k, l.Accepts N f j h d n

lemma accepts_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (f : β → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) :
    l.Accepts (N ∘ Word.map a) f j h d n ↔ l.Accepts N (f ∘ a) j h d n := by
  simp only [WLabel.Accepts, WLabel.test, Meets, Function.comp_apply, Word.map, Word.map_map]
  rfl

lemma pass_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (h d : ℝ) (f : β → Ainf p) :
    Pass (N ∘ Word.map a) l h d f ↔ Pass N l h d (f ∘ a) := by simp only [Pass, accepts_map]

variable {N N' : Word S (Cp p) α → ℝ} {l : WLabel S}
variable {h d : ℝ} {f : α → Ainf p} {j : ℤ} {n : ℕ}

lemma accepts_mono (g : N' ≤ N) (u : l.Accepts N f j h d n) :
    l.Accepts N' f j h d n :=
  fun V s i b e => (g _).trans (u V s i b e)

lemma Pass.mono (u : Pass N l h d f) (g : N' ≤ N) : Pass N' l h d f :=
  fun j r n hn => accepts_mono g (u j r n hn)

lemma pass_lim {ι : Type} {w : ι → Word S (Cp p) α → ℝ}
    {F : Filter ι} [F.NeBot] (lim : Tendsto w F (𝓝 N))
    (ev : ∀ᶠ i in F, Pass (w i) l h d f) :
    Pass N l h d f := by
  intro j r n hn V s i b e
  exact le_of_tendsto (tendsto_pi_nhds.mp lim _) (ev.mono fun _ t => t j r n hn V s i b e)

lemma pass_world [World.Rules S p] (w : World S p α) :
    Pass w.N l h d f ↔ w.Hit l h d f := by
  constructor
  · obtain ⟨j,r⟩ := (l.eventually_ready p h d).exists
    exact fun t => (World.Rules.accepts w l j h d r f).mpr (t j r)
  · exact fun t j r => (World.Rules.accepts w l j h d r f).mp t

end

namespace Session

variable [Finite Ω] [Nonempty Ω] {x y : Session S v Ω} {R : Arena C v.2}
variable {l : WLabel S} {c c' h d : ℝ} {f g : Ω → Ainf v.1} {j : ℤ}

def Has (x : Session S v Ω) (R : Arena C v.2) (c : ℝ) (l : WLabel S)
    (h d : ℝ) (f : Ω → Ainf v.1) : Prop :=
  Pass (R.N x.c x.ts c) l h d f

lemma has_comp {a : Ω → α} {b : α → Ainf v.1} :
    x.Has R c l h d (b ∘ a) ↔ Pass (x.signal R c a) l h d b :=
  (pass_map ..).symm

lemma has_id :
    x.Has R c l h d f ↔ Pass (x.signal R c f) l h d id :=
  has_comp (b := id)

lemma Has.subsession (u : x.Has R c l h d f) (hx : x.Open c f) (q : x.Sub y)
    (vy : y.valid) : y.Has R c l h d f :=
  has_id.mpr ((has_id.mp u).mono (hx.sub_signal R q vy))

variable [World.Rules S v.1]

lemma has_world {a : Ω → α} {w : World S v.1 α} (hw : w.N = x.signal R c a)
    (l : WLabel S) (h d) (b : α → Ainf v.1) :
    x.Has R c l h d (b ∘ a) ↔ w.Hit l h d b := by rw [has_comp, ← hw, pass_world]

lemma has_id_world {w} (hw : World.N w = x.signal R c f) :
    x.Has R c l h d f ↔ w.Hit l h d id :=
  has_world hw l h d id

lemma Open.has_iff (hx : x.Open c f) (r : l.Ready v.1 j h d) :
    x.Has R c l h d f ↔ ∀ n < l.k, l.Accepts (R.N x.c x.ts c) f j h d n := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw,World.Rules.accepts w l j h d r id,hw,signal]
  simp only [accepts_map, Function.id_comp]

lemma Open.installed (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (inst : l.compile f j c h d ⊆ x.ts) :
    x.Has R c l h d f := by
  rw [hx.has_iff r]
  intro n hn
  have ht : l.test f j c h d n ∈ x.ts :=
    inst ((l.mem_compile ..).mpr ⟨n,hn,rfl⟩)
  exact R.test hx.valid ht

lemma Has.shift (u : x.Has R c l h d f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-(c'-c)) f := by
  obtain ⟨w,hw⟩ := hx.world R
  obtain ⟨w',hw'⟩ := hy.world R
  rw [has_id_world hw']
  refine World.Rules.shift_hit ?_ ((has_id_world hw).mp u)
  intro F U i _ b e z
  rw [hw,hw']
  exact hx.transport R hy F U i b e z

lemma Has.recenter (u : x.Has R c l h (d-c) f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-c') f := by
  rw [show d-c'=d-c-(c'-c) by ring]
  exact u.shift hx hy

lemma Open.has_exact (hx : x.Open c f) (hy : x.Open d f) :
    x.Has R c l 0 (d-c) f := by
  refine Has.recenter (c := d) ?_ hy hx
  obtain ⟨w,hw⟩ := hy.world R
  rw [has_id_world hw]
  exact World.Rules.hit_free w l _ _ _ (by simp)

lemma Has.mono (u : x.Has R c l h d f) (hx : x.Open c f) {k : ℕ} {h' d' : ℝ}
    (hk : k ≤ l.k) (le : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    x.Has R c {l with k} h' d' f := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw] at u ⊢
  exact World.Rules.hit_mono u hk le

lemma Has.shallow (u : x.Has R c l h d f) (hx : x.Open c f) {d' : ℝ}
    (le : d' ≤ d) : x.Has R c l h d' f := by
  obtain ⟨_,_,ha,sub⟩ := l.pos
  exact u.mono hx le_rfl (fun _ hq => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (ha.trans (sub hq).1).le))

lemma Has.diff (u : x.Has R c l h d f) (t : x.Has R c l h d g)
    (hf : x.Open c f) (hg : x.Open c g) :
    x.Has R c l h d (f-g) := by
  have hx : x.Open c (fun a => (f a, g a)) :=
    ⟨hf.valid, fun _ _ e => Prod.ext (hf.held e) (hg.held e)⟩
  obtain ⟨w,hw⟩ := hx.world R
  exact (has_world hw l h d (Prod.fst-Prod.snd)).mpr
    (((has_world hw l h d Prod.fst).mp u).sub ((has_world hw l h d Prod.snd).mp t))

end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
