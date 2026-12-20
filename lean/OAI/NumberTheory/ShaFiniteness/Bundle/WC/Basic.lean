module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

/-!
Basic degree and interval API.
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


omit [W.Sound] in
theorem good_of_le {U} {c : ℝ} (h : ↑c ≤ A.deg U) : A.Good U :=
  ((WithBot.bot_lt_coe c).trans_le h).ne'

@[simp] theorem good_bot : A.Good ⊥ := by simp [Good]

@[simp] theorem deg_top : A.deg ⊤ = ↑A.mass := A.good_top.price

omit [W.Sound] in
@[simp] theorem price_top : A.price ⊤ = A.mass := rfl

@[simp] theorem price_bot : A.price ⊥ = 0 := A.price_eq A.deg_bot

section
omit [W.Sound]
variable {A}
theorem Neutral.good {U} (h : A.Neutral U) : A.Good U :=
  A.good_of_le (c:=0) (le_of_eq h.symm)

theorem Neutral.price {U} (h : A.Neutral U) : A.price U = 0 := A.price_eq h

theorem Semistable.mass (h : A.Semistable) : A.mass = 0 := h.top.price
end


@[simp] theorem neutral_bot : A.Neutral ⊥ := A.deg_bot

theorem deg_subWith (U R e h) (X : U.sub.Cut) :
    (A.subWith U R e h).deg X = A.deg (U.incl.map X) := by
  obtain rfl := funext e
  exact A.deg_sub U h X


theorem good_sub (U h) (X : U.sub.Cut) :
    (A.sub U h).Good X ↔ A.Good (U.incl.map X) := by rw [Good,deg_sub,Good]

theorem good_quot (U h) (X : U.quot.Cut) :
    (A.quot U h).Good X ↔ A.Good (U.proj.comap X) := by
  rw [Good,deg_quot,Good]
  simp

@[simp] theorem mass_sub (U h) : (A.sub U h).mass = A.price U := by
  apply price_eq
  rw [deg_sub, Obj.Hom.map_top, Cut.range_incl]
  exact h.price

@[simp] theorem mass_quot (U h) : (A.quot U h).mass = A.mass - A.price U := by
  apply price_eq
  rw [deg_quot, Obj.Hom.comap_top, deg_top, sub_eq_add_neg, WithBot.coe_add]

@[simp] theorem mass_prod : (A.prod B).mass = A.mass + B.mass := by
  apply price_eq
  have h := A.deg_prod B ⊤ ⊤
  rw [Cut.prod_top_top,deg_top,deg_top,deg_top] at h
  rw [deg_top,WithBot.coe_add]; exact h

section
variable (D N : A.obj.Cut) (le : D ≤ N) (hd : A.Good D) (hn : A.Good N)

theorem span_good (le : D ≤ N) (hd : A.Good D) (hn : A.Good N) :
    (A.quot D hd).Good (D.proj.map N) := by
  rw [good_quot, Obj.Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le]
  exact hn


@[implicit_reducible]
def interval (le : D ≤ N) (hd : A.Good D) (hn : A.Good N) : W.Bundle :=
  (A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (A.span_good D N le hd hn)

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut.comap_map_interval {C : Stage} {X : C.Obj} {D N : X.Cut}
    (le : D ≤ N) (U : (D.interval N).Cut) :
    D.proj.comap ((D.proj.map N).incl.map U) = D.pre N U := by
  ext x
  rw [Obj.Hom.mem_comap, Obj.Hom.mem_map, Cut.mem_pre]
  constructor
  · rintro ⟨y,hy,e⟩
    have hx : x ∈ D.proj.comap (D.proj.map N) :=
      Obj.Hom.mem_comap.mpr (e ▸ (D.proj.map N).incl_mem y)
    rw [Obj.Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le] at hx
    refine ⟨hx, ?_⟩
    exact (show y = D.cls N ⟨x,hx⟩ from (D.proj.map N).incl_injective e) ▸ hy
  · exact fun ⟨hx,k⟩ => ⟨_,k,rfl⟩

theorem deg_interval (X : (D.interval N).Cut) :
    (A.interval D N le hd hn).deg X =
      A.deg (D.pre N X) + ↑(-A.price D) := by
  unfold Bundle.interval; rw [deg_subWith,deg_quot]
  rw [Cut.comap_map_interval le]

theorem good_interval (X : (D.interval N).Cut) :
    (A.interval D N le hd hn).Good X ↔ A.Good (D.pre N X) := by
  rw [Good,deg_interval,Good]
  simp

@[simp] theorem mass_interval :
    (A.interval D N le hd hn).mass = A.price N - A.price D := by
  apply price_eq
  rw [deg_interval,Cut.pre_top,hn.price,sub_eq_add_neg,WithBot.coe_add]

end


/-- Transport along a face identification. -/
@[implicit_reducible]
def transport {G} (e : A.face.Iso G) : W.Bundle :=
  (Sound.transport_ex A e).choose.bundle

theorem basisChange {G} (e : A.face.Iso G) : A.BasisChange (A.transport e) e :=
  (Sound.transport_ex A e).choose_spec

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
