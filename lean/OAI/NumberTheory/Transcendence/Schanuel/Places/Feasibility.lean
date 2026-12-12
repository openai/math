module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Schanuel.Places.Invariance
import OAI.NumberTheory.Transcendence.Schanuel.Places.Dilation

/-!
# Feasibility of a joint mean

Tensor products combine individual bounds into additive inequalities. An extension theorem then
gives a stationary mean satisfying the bounds simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}
variable {v : Profile} {μ : Law}

@[expose] public section

/-- Only depends on the values on a finite set. -/
def SmallView (f : Arch → ℝ) : Prop :=
  ∃ t : Set ℂ, t.Finite ∧ ∀ σ τ : Arch, (∀ x ∈ t, σ x = τ x) → f σ = f τ

structure Cyl (f : Arch → ℝ) : Prop where
  light : ArchLogBounded f
  view : SmallView f

def Clear (μ : Law) (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ},
    Move 1 L L' r →
    ∀ {x : X → ℂ}, x ≠ 0 →
    ∀ {f}, Cyl f → (∀ s : Sample v 1, s.P.log L (s.σ ∘ x) ≤ f s.σ) →
      due v L L' x r ≤ μ.arch f + μ.fin (fun w => (Place.fin w).lmax x)

lemma SmallView.bin {f g} (hf : SmallView f) (hg : SmallView g) (op : ℝ → ℝ → ℝ) :
    SmallView (fun σ => op (f σ) (g σ)) := by
  obtain ⟨t,ht,e⟩ := hf
  obtain ⟨u,hu,d⟩ := hg
  refine ⟨_, ht.union hu, fun σ τ h => ?_⟩
  dsimp only
  rw [e σ τ (fun _ hx => h _ (.inl hx)), d σ τ (fun _ hx => h _ (.inr hx))]

namespace Cyl

variable {f g : Arch → ℝ}

lemma const (c : ℝ) : Cyl (fun _ => c) :=
  ⟨ArchLogBounded.const c, ∅, Set.finite_empty, fun _ _ _ => rfl⟩

lemma log (x : ℂ) : Cyl (fun σ => (Place.arch σ).log x) := by
  refine ⟨.log x, {x}, Set.finite_singleton _, fun σ τ h => ?_⟩
  simp [Place.log, h x (Set.mem_singleton _)]

lemma add (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => f σ + g σ) :=
  ⟨hf.light.add hg.light, hf.view.bin hg.view (· + ·)⟩

lemma neg (hf : Cyl f) : Cyl (fun σ => -f σ) :=
  ⟨hf.light.neg, hf.view.bin hf.view (fun x _ => -x)⟩

lemma abs (hf : Cyl f) : Cyl (fun σ => |f σ|) :=
  ⟨hf.light.abs, hf.view.bin hf.view (fun x _ => |x|)⟩

lemma max (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => max (f σ) (g σ)) :=
  ⟨hf.light.max hg.light, hf.view.bin hg.view Max.max⟩

lemma min (hf : Cyl f) (hg : Cyl g) : Cyl (fun σ => min (f σ) (g σ)) :=
  ⟨hf.light.min hg.light, hf.view.bin hg.view Min.min⟩

end Cyl

end

/-! ## Bridge tickets -/

structure Ticket where
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  L : Layout Plane X
  L' : Layout Plane X
  r : ℝ
  move : Move 1 L L' r
  x : X → ℂ
  nz : x ≠ 0

attribute [instance] Ticket.finite Ticket.nonempty

namespace Ticket

def price (t : Ticket) (s : Sample v 1) : ℝ :=
  s.P.log t.L (s.σ ∘ t.x)

def hurdle (μ : Law) (v : Profile) (t : Ticket) : ℝ :=
  due v t.L t.L' t.x t.r - μ.fin (fun w => (Place.fin w).lmax t.x)

variable {I : Type} [Fintype I] (t : I → Ticket)

def pi : Ticket where
  X := ∀ i, (t i).X
  L := Layout.pi (fun i => (t i).L)
  L' := Layout.pi (fun i => (t i).L')
  r := ∑ i, (t i).r
  move := Move.pi fun i => (t i).move
  x := tpi (fun i => (t i).x)
  nz := by
    choose j hj using fun i => Function.ne_iff.mp (t i).nz
    exact Function.ne_iff.mpr ⟨j, Finset.prod_ne_zero_iff.mpr fun i _ => hj i⟩

lemma price_pi (s : Sample v 1) :
    (pi t).price s = ∑ i, (t i).price s := by
  dsimp [price, pi]
  rw [show s.σ ∘ tpi (fun i => (t i).x) = tpi (fun i => s.σ ∘ (t i).x) by ext; simp]
  exact s.P.log_prod _ (fun i => conjugated_ne s.σ (t i).nz)

lemma lmax_pi (w : Place) :
    w.lmax (pi t).x ≤ ∑ i, w.lmax (t i).x := by
  refine w.lmax_le (pi t).nz fun j => ?_
  change w.abv (∏ i, (t i).x (j i)) ≤ _
  rw [map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.abv.nonneg _) (fun _ _ => w.le_exp_lmax ..)

lemma hurdle_pi (μ : Law) (v : Profile) :
    ∑ i, (t i).hurdle μ v ≤ (pi t).hurdle μ v := by
  unfold hurdle
  rw [Finset.sum_sub_distrib, ← mean_sum]
  refine sub_le_sub (le_of_eq ?_) (μ.fin_mono (.lmax _) (.sum _ fun _ _ => .lmax _)
    (fun _ => lmax_pi t _))
  have e (L : ∀ i, Layout Plane (t i).X) :
      ice v (Layout.pi L) (tpi (fun i => (t i).x)) = ∑ i, ice v (L i) (t i).x := by
    unfold ice
    rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp _ _ (t i).nz).ne')]
  simp only [pi, due, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end Ticket

/-! ## Feasibility -/

def Ok (μ : Law) (v : Profile) (f : Sample v 1 → ℝ) : Prop :=
  ∃ (t : Ticket) (g : Arch → ℝ), Cyl g ∧ μ.arch g ≤ t.hurdle μ v ∧
    ∀ s : Sample v 1, t.price s ≤ f s + g s.σ

namespace Ok

lemma via {f : Sample v 1 → ℝ} {g} (hg : Cyl g)
    (h : ∀ s, g s.σ - μ.arch g ≤ f s) : Ok μ v f := by
  refine ⟨Ticket.pi (Empty.elim), _, hg.neg.add (.const (μ.arch g)), ?_, ?_⟩
  · rw [mean_add, mean_neg, μ.arch_const, neg_add_cancel]
    simpa using Ticket.hurdle_pi Empty.elim μ v
  · intro s
    simp only [Ticket.price_pi, Finset.univ_eq_empty, Finset.sum_empty]
    linarith only [h s]

lemma positive {f} (h : ∀ s, 0 ≤ f s) : Ok μ v f :=
  via (.const 0) (fun s => by simpa using h s)

lemma bound (x : ℂ) :
    ∃ c, Ok μ v (fun s => c * (Place.arch s.σ).a - |(Place.arch s.σ).log x|) :=
  ⟨μ.arch (fun σ => |(Place.arch σ).log x|),
    via (Cyl.log x).abs.neg (fun s => by rw [mean_neg]; simp)⟩

lemma add {f g} (hf : Ok μ v f) (hg : Ok μ v g) : Ok μ v (fun s => f s + g s) := by
  obtain ⟨t,a,ha,la,pa⟩ := hf
  obtain ⟨u,b,hb,lb,pb⟩ := hg
  refine ⟨Ticket.pi (cond · t u), _, ha.add hb, ?_, fun s => ?_⟩
  · rw [mean_add]
    refine le_trans ?_ (Ticket.hurdle_pi _ μ v)
    rw [Fintype.sum_bool]
    exact add_le_add la lb
  · rw [Ticket.price_pi, Fintype.sum_bool, add_add_add_comm (f s)]
    exact add_le_add (pa s) (pb s)

lemma consistent (hc : Clear μ v) : ¬ Ok μ v (fun _ => -1) := by
  rintro ⟨t,g,hg,le,h⟩
  have k := hc t.move t.nz ((Cyl.const (-1)).add hg) h
  rw [mean_add, μ.arch_const] at k
  unfold Ticket.hurdle at le
  linarith only [k, le]

lemma stable (hv : TightConic v) {f} (hf : Ok μ v f) (z : Plane) :
    Ok μ v (fun s => f (shift hv z s)) := by
  obtain ⟨t,g,hg,le,h⟩ := hf
  refine ⟨{ t with
    L := t.L.map (z + ·)
    L' := t.L'.map (z + ·)
    move := move_shift t.move z }, g, hg, ?_, ?_⟩
  · simp only [Ticket.hurdle, due_shift hv]
    exact le
  · intro s
    simpa only [Ticket.price, shift, Thermal.translate_log] using h (shift hv z s)

lemma ticket (t : Ticket) :
    Ok μ v (fun s => t.price s - t.hurdle μ v) :=
  ⟨t, _, .const (t.hurdle μ v), (μ.arch_const _).le, fun _ => (sub_add_cancel ..).ge⟩

end Ok

/-! ## Heating -/

public theorem heat (hv : TightConic v) (hc : ∀ μ, Clear μ v) : HasConicProfile := by
  refine ⟨v, hv.tight, hv.conic, fun μ => ?_⟩
  obtain ⟨M,h1,pos,stat⟩ := stationary_extension (fun s : Sample v 1 => Place.arch s.σ)
    (Ok μ v) Ok.positive Ok.add Ok.bound (Ok.consistent (hc μ))
    (shift hv) (fun _ _ => rfl) (shift_shift hv) (Ok.stable hv)
  change M (fun _ => 1) = 1 at h1
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : SampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (Ok.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ Sample.σ)
  have proj {f} (hf : Cyl f) : push f = μ.arch f := by
    have ge {g} (hg : Cyl g) : μ.arch g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.arch g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (SampleLogBounded.const _)) (Ok.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : Law := { μ with
    arch := push
    arch_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    arch_one := h1
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine source hv {
      arch := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_
      slide := shift hv
      slide_σ := fun _ _ => rfl
      slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
      stationary := stat }
    intro X _ _ L L' r h x hx
    let t : Ticket := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ v ≤ _
    rw [← const (t.hurdle μ v), ← sub_nonneg, ← mean_sub]
    exact pos ((SampleLogBounded.price ..).sub (SampleLogBounded.const _)) (Ok.ticket t)
  · ext x
    exact congrArg₂ (· + ·) (proj ((Cyl.log x).max (.const 0))) rfl
  · intro s t ht he
    refine proj ⟨(ArchLogBounded.const 1).indicator s, t, ht, fun σ τ h => ?_⟩
    have e : σ ∈ s ↔ τ ∈ s := ⟨he σ τ h, he τ σ (fun x hx => (h x hx).symm)⟩
    by_cases hs : σ ∈ s
    · simp [hs, e.mp hs]
    · simp [hs, e.not.mp hs]

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
