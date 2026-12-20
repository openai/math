/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [ColdPage z]

theorem ev_small {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.sharp.v] s.mu) :
    z.ev s x = z.vx x s.mu 1 := by
  have e := z.ev_vx hs (hx.pass hs.mu h)
  rw [z.ev_self hs, z.ver_one hs, Hom.id_comp, Hom.id_comp] at e
  exact e.symm

theorem ev_inj_small [SectionPage z] {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.sharp.v] s.mu) :
    (z.ev s x).Injective := by
  rw [z.ev_small hs hx h]
  exact z.vx_inc_inj (hx.pass hs.mu h)

theorem ev_large {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.sharp.v] x) :
    (z.ev s x).comp (z.vx s.mu x 1) = Hom.id _ := by
  rw [z.ev_vx hs (hs.mu.pass hx h), z.ver_one hs, Hom.id_comp]
  exact z.ev_self hs

theorem ev_surj_large {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.sharp.v] x) :
    (z.ev s x).Surjective := by
  intro _ a
  exact ⟨_, by simpa using Hom.congr (z.ev_large hs hx h) a⟩

theorem res_eq {s t} (hs : z.Live s) (ht : t ≤ s) :
    z.res s t = z.ev t s.mu := by
  rw [← z.res_ev hs ht hs.mu, z.ev_self hs, Hom.comp_id]

theorem res_self {s} (hs : z.Live s) : z.res s s = Hom.id _ :=
  (z.res_eq hs le_rfl).trans (z.ev_self hs)

theorem res_comp {s t u} (hs : z.Live s) (ht : t ≤ s) (hu : u ≤ t) :
    (z.res t u).comp (z.res s t) = z.res s u := by
  rw [z.res_eq hs ht, z.res_eq hs (hu.trans ht)]
  exact z.res_ev (hs.mono ht) hu hs.mu

theorem res_surj {s t} (hs : z.Live s) (ht : t ≤ s) : (z.res s t).Surjective := by
  intro _ a
  have e := z.res_ev hs ht (hs.mono ht).mu
  rw [z.ev_self (hs.mono ht)] at e
  exact ⟨_, by simpa using Hom.congr e a⟩

variable [SectionPage z]

omit [ColdPage z] in
theorem dim_X_mass {s} (hs : z.Live s) : (z.X s).dim = z.unit * z.G.res s.mu :=
  z.dim_V_mass hs.mu

section
variable {x} {I : NSA.Obj.{0}} [z.G.Small I] {s : I → Slot}
variable (hx : z.Width x) (leg : Legal s) (hs : ∀ i, z.Live (s i))
variable (apart : ∀ i j, i ≠ j → (s i).Apart (s j))
include hx leg hs apart

theorem ev_pi_inj (h : z.G.res x ≤ Scale.sum (fun i => z.G.res (s i).mu)) :
    (Hom.pi (fun i => z.ev (s i) x)).Injective := by
  rw [Hom.injective_iff_dim_le_rank, Hom.rank, z.ev_pi_dim_mass hx leg hs apart,
    z.dim_V_mass hx, min_eq_left h]

theorem ev_pi_surj (h : Scale.sum (fun i => z.G.res (s i).mu) ≤ z.G.res x) :
    (Hom.pi (fun i => z.ev (s i) x)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank, Hom.rank, z.ev_pi_dim_mass hx leg hs apart,
    min_eq_right h, HX.Obj.dim_pi (fun i => z.X (s i))]
  rw [← Scale.sum_mul (G := z.G) (I := I)]
  · exact le_of_eq (congrArg Scale.sum (funext (fun i => z.dim_X_mass (hs i))))
  exact Scale.legal_res_of_mod (by legal) (fun i => by trop [hs i])

end

omit [SectionPage z] in
theorem ev_pair_dim_mass {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t) :
    ((z.ev s x).pair (z.ev t x)).rank =
      z.unit * min (z.G.res x) (z.G.res s.mu + z.G.res t.mu) := by
  let F (i : fixed Bool) : Slot := ★(if i then t else s)
  have leg : Legal F := by unfold F; legal
  have hs' : F (std false) = s := by standardize; rfl
  have ht' : F (std true) = t := by standardize; rfl
  have cases' (i : fixed Bool) : i = std false ∨ i = std true := by
    standardize; cases i <;> simp
  have live (i) : z.Live (F i) := by
    rcases cases' i with rfl|rfl <;> simpa [hs',ht']
  have ap (i j) (h : i ≠ j) : (F i).Apart (F j) := by
    rcases cases' i with rfl|rfl <;> rcases cases' j with rfl|rfl
    · exact (h rfl).elim
    · rwa [hs',ht']
    · rw [hs',ht']; exact Or.symm apart
    · exact (h rfl).elim
  have d := z.ev_pi_dim_mass hx leg live ap
  have leg' : Legal (fun i => z.G.res (F i).mu) :=
    Scale.legal_res_of_mod (by legal) (fun i => by trop [live i])
  have univ : HFinset.univ (fixed Bool) = insert (std false) (insert (std true) ∅) := by
    standardize; ext i; cases i <;> simp
  have eq {s t : HFinset (fixed Bool)} [z.G.Light s] [z.G.Light t] (e : s = t)
      (f : fixed Bool → z.G.R) : Scale.sumOn s f = Scale.sumOn t f := by subst t; rfl
  have n1 : std false ∉ insert (std true) (∅ : HFinset (fixed Bool)) := by standardize; simp
  have n2 : std true ∉ (∅ : HFinset (fixed Bool)) := by standardize; simp
  rw [Scale.sum, eq univ,
    Scale.sumOn_insert _ n1 leg', Scale.sumOn_insert _ n2 leg',
    Scale.sumOn_empty leg', add_zero, hs', ht'] at d

  let f i := z.ev (F i) x
  have ker : (Hom.pi f).ker = ((z.ev s x).pair (z.ev t x)).ker := by
    ext a
    rw [Hom.mem_ker, Hom.mem_ker, Hom.pair_apply]
    have h : Hom.pi f a = 0 ↔ ∀ i, f i a = 0 := by
      constructor
      · intro h i
        rw [← Hom.eval_pi (f := f), h]; simp
      · intro h
        ext i
        rw [Hom.eval_pi (f := f), h]; simp
    rw [h]
    simp [HX.Obj.El.ext_iff]
    constructor
    · intro h
      exact ⟨by rw [← hs']; exact h _, by rw [← ht']; exact h _⟩
    · rintro ⟨a,b⟩ i
      rcases cases' i with rfl|rfl
      · rw [← hs'] at a; exact a
      · rw [← ht'] at b; exact b
  rw [← d, Hom.rank]
  apply add_left_cancel (a := (Hom.pi f).ker.dim)
  rw [Hom.dim_ker_add_range, ker, Hom.dim_ker_add_range]

theorem ev_pair_inj {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t)
    (h : x ≤ₐ[z.G.v] s.mu + t.mu) :
    ((z.ev s x).pair (z.ev t x)).Injective := by
  rw [Hom.injective_iff_dim_le_rank, z.ev_pair_dim_mass hs ht hx apart, z.dim_V_mass hx]
  exact mul_le_mul_of_nonneg_left (le_min le_rfl (by rtrop)) z.unit_nonneg

theorem ev_pair_surj {s t x} (hs : z.Live s) (ht : z.Live t)
    (hx : z.Width x) (apart : s.Apart t)
    (h : s.mu + t.mu ≤ₐ[z.G.v] x) :
    ((z.ev s x).pair (z.ev t x)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank, z.ev_pair_dim_mass hs ht hx apart,
    HX.Obj.dim_prod, z.dim_X_mass hs, z.dim_X_mass ht]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_min (by rtrop) le_rfl) z.unit_nonneg

theorem ev_inj {s x} (hs : z.Live s) (hx : z.Width x) (h : x ≤ₐ[z.G.v] s.mu) :
    (z.ev s x).Injective := by
  rcases le_total x s.mu with g|g
  · exact z.ev_inj_small hs hx (by trop)
  refine ((z.ev_surj_large hs hx (by trop)).bijective ?_).1
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left (by rtrop) z.unit_nonneg

theorem ev_surj {s x} (hs : z.Live s) (hx : z.Width x) (h : s.mu ≤ₐ[z.G.v] x) :
    (z.ev s x).Surjective := by
  rcases le_total s.mu x with g|g
  · exact z.ev_surj_large hs hx (by trop)
  refine ((z.ev_inj_small hs hx (by trop)).bijective ?_).2
  rw [z.dim_V_mass hx,z.dim_X_mass hs]
  exact mul_le_mul_of_nonneg_left (by rtrop) z.unit_nonneg

end Plates
end OAI.NumberTheory.RankCircuits.Square
