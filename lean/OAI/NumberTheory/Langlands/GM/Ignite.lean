module

public import OAI.NumberTheory.Langlands.GM.Delta
public import OAI.NumberTheory.Langlands.GM.FlameSpan

/-!
# Existence of primitive vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


open LAG

lemma Delta.right {w : Weight G} {f} (hf : Delta w f) (c : Crown G)
    (t : Tor G) {u} (hu : u ∈ UpWing G) (ha : a ∈ idComp ℂ G) :
    f (a * (torPoint t * u)) = f a * t w := by
  refine (hf.reg.comp (regular_id.mul regular_const)).eqOn_zClosure
    (hf.reg.mul regular_const) ?_ (c.diadem.cell_dense c.toPlaced ha)
  rintro _ ⟨l,hl,r,v,hv,rfl⟩
  change f (_ * (torPoint t * u)) = f _ * t w
  have e := (c.hasCut.tor_steady t).inv.up_conj hv
  rw [inv_inv] at e
  rw [hf.cell l hl r v hv,
    show l * torPoint r * v * (torPoint t * u) =
      l * torPoint (r*t) * ((torPoint t)⁻¹ * v * torPoint t * u) by rw [map_mul]; group,
    hf.cell l hl _ _ ((UpWing G).mul_mem e hu)]
  rfl

theorem Dominant.flame (c : Crown G) {w : Weight G} (hw : Dominant w) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J) (v : J → ℂ),
      s.Flame w v ∧ v ≠ 0 := by
  let H := idComp ℂ G
  obtain ⟨f,hf⟩ := hw.delta c.diadem c.toPlaced
  obtain ⟨J,_,_,s,u,x,hx⟩ := coeff_gl hf.reg
  let K : Submodule ℂ (J → ℂ) := {
    carrier := {y | ∀ g ∈ H, u ⬝ᵥ s.play g y = 0}
    zero_mem' := fun _ _ => by simp
    add_mem' hy hz g hg := by rw [map_add,dotProduct_add,hy g hg,hz g hg,add_zero]
    smul_mem' a _ hy g hg := by rw [map_smul,dotProduct_smul,hy g hg,smul_zero] }
  have ks : s.Stable H K := by
    intro b hb y hy g hg
    change u ⬝ᵥ s.play g (s.play b y) = 0
    rw [← s.play_mul]
    exact hy _ (H.mul_mem hg hb)
  let v := x - ortProj K *ᵥ x
  have vo : v ∈ ort K := sub_ortProj K x
  have ev (g) (hg : g ∈ H) : u ⬝ᵥ s.play g v = f g := by
    have e := ortProj_mem K x g hg
    unfold v
    rw [map_sub, dotProduct_sub, e, sub_zero, hx]
    rfl
  have aux (t : Tor G) (z) (hz : z ∈ UpWing G) :
      s.play (torPoint t * z) v = t w • v := by
    have mem := H.mul_mem (c.hasCut.tor_comp t) (c.hasCut.wing_comp hz)
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (ort_isCompl K).disjoint
    · intro g hg
      rw [map_sub,dotProduct_sub,← s.play_mul,ev _ (H.mul_mem hg mem),hf.right c t hz hg,
        map_smul,dotProduct_smul, ev g hg,smul_eq_mul,mul_comm,sub_self]
    · exact (ort K).sub_mem
        (ks.ort (fun _ => c.id_comp.star_mem) _ mem _ vo) ((ort K).smul_mem _ vo)
  refine ⟨J, _, _, s, v, ⟨Shape.node_iff.mpr (fun t => ?_), fun z hz => ?_⟩, ?_⟩
  · simpa using aux t 1 (UpWing G).one_mem
  · simpa using aux 1 z hz
  · intro h
    have := ev 1 H.one_mem
    simp [h,hf.one] at this
