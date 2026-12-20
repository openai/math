module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {α : Type*} {l : Filter α}

lemma tendsto_eval (A : Amp X) {f : α → X → ℂ} {g : X → ℂ}
    (hf : ∀ a, Continuous (f a)) (hg : Continuous g)
    (t : ∀ x, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto (fun a => A (f a)) l (𝓝 (A g)) := by
  obtain ⟨c,s,k,h⟩ := A.bounded
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let d := ε / (c+1)
  have c1 : 0 < c+1 := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
  have hd : 0 < d := div_pos e c1
  have hcd : c*d < ε :=
    (mul_lt_mul_of_pos_right (show c < c+1 by linarith) hd).trans_eq
      (mul_div_cancel₀ _ c1.ne')
  have hs : ∀ᶠ z in 𝓝ˢ s ×ˢ l, dist (f z.2 z.1) (g z.1) < d := by
    refine k.mem_nhdsSet_prod_of_forall (fun x _ => ?_)
    exact (((t x).comp (tendsto_snd.prodMk tendsto_fst)).dist ((hg.tendsto x).comp tendsto_fst)).eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨_,u,_,v,p⟩ := mem_prod_iff.mp hs
  filter_upwards [v] with a ha
  refine (h.dist (hf a) hg hd.le ?_).trans_lt hcd
  exact fun x hx => le_of_lt (p (a := (x,a)) ⟨subset_of_mem_nhdsSet u hx,ha⟩)

def Converges (l : Filter α) (u : α → Amp X) (A : Amp X) :=
  ∀ (f : X → ℂ), Continuous f → Tendsto (fun a => u a f) l (𝓝 (A f))

variable {u : α → Amp X} {A B : Amp X}

lemma Converges.unique [l.NeBot] (h : Converges l u A) (g : Converges l u B) : A = B :=
  ext fun f hf => tendsto_nhds_unique (h f hf) (g f hf)

lemma Converges.congr {v : α → Amp X} (h : Converges l u A) (e : u =ᶠ[l] v) :
    Converges l v A :=
  fun f hf => (h f hf).congr' (e.mono fun _ eq => by rw [eq])

lemma converges_const (A : Amp X) : Converges l (fun _ => A) A :=
  fun _ _ => tendsto_const_nhds

lemma Converges.push {p : X → Y} (h : Converges l u A) (c : Continuous p) :
    Converges l (fun a => (u a).push p) (A.push p) := by
  intro f hf
  simp only [push_apply _ c hf]
  exact h _ (hf.comp c)

lemma converges_push (A : Amp X) {p : α → X → Y} {q : X → Y}
    (hp : ∀ a, Continuous (p a)) (hq : Continuous q)
    (t : ∀ x, Tendsto (fun z => p z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (q x))) :
    Converges l (fun a => A.push (p a)) (A.push q) := by
  intro f hf
  simp only [push_apply _ (hp _) hf, push_apply _ hq hf]
  exact A.tendsto_eval (fun a => hf.comp (hp a)) (hf.comp hq)
    (fun x => (hf.tendsto _).comp (t x))

lemma Converges.within [l.NeBot] {s : Set X} (h : Converges l u A)
    (e : ∀ᶠ a in l, (u a).Within s) : A.Within s :=
  fun _ _ hf hg eq => tendsto_nhds_unique_of_eventuallyEq (h _ hf) (h _ hg)
    (e.mono fun _ ha => ha hf hg eq)

variable [Group X] [IsTopologicalGroup X]

lemma Converges.mul_right (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => u a * D) (A * D) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  exact h _ (by fun_prop)

lemma Converges.mul_left (h : Converges l u A) (D : Amp X) :
    Converges l (fun a => D * u a) (D * A) := by
  intro f hf
  simp only [mul_apply _ _ hf]
  simp_rw [D.swap _ (F := fun x y => f (x*y)) (by fun_prop)]
  exact h _ (by fun_prop)

lemma Converges.commute [l.NeBot] (h : Converges l u A) (e : ∀ᶠ a in l, Commute (u a) B) :
    Commute A B :=
  ((h.mul_right B).congr (v := fun a => B * u a) e).unique (h.mul_left B)

end OAI.NumberTheory.RankCircuits.LT.Amp
