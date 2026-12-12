module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift

/-!
# Periods and universal vector extensions under base change
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {k K : Type} [Field k] [Field K] {u : Sp k ⟶ Sp K}
variable {s : (Sp k).pt ℂ} {t : (Sp K).pt ℂ}
variable [AGp.ExpTheory]

namespace AGp

variable {G H : AGp (Sp k)} {G' H' : AGp (Sp K)}

namespace Cart

variable (a : Cart u G G') (e : u.pt s = t)
variable {Y : Type} [AddCommGroup Y] {j : Y →+ G.ratPt} {j' : Y →+ G'.ratPt}

/-- Equivalence on relative lattices under base change. -/
def dLambda (w : ∀ y, a.liftRat (j' y) = j y) :
    G.Lambda j s ≃ₗ[ℤ] G'.Lambda j' t where
  toFun x := ⟨a.d e x.log, x.u, by
    rw [← pt_exp, x.exp_log, ← w, pt_ratMap_liftRat]⟩
  invFun x := ⟨(a.d e).symm x.log, x.u, (a.pt e).injective (by rw [← w]; simp)⟩
  left_inv x := Lambda.ext ((a.d e).symm_apply_apply _) rfl
  right_inv x := Lambda.ext ((a.d e).apply_symm_apply _) rfl
  map_add' x y := Lambda.ext (by simp) rfl
  map_smul' n x := Lambda.ext (by simp) rfl

variable (w : ∀ y, a.liftRat (j' y) = j y)

@[simp] lemma log_dLambda (x : G.Lambda j s) :
    (a.dLambda e w x).log = a.d e x.log := rfl

@[simp] lemma u_dLambda (x : G.Lambda j s) : (a.dLambda e w x).u = x.u := rfl

@[simp] lemma log_symm_dLambda (x : G'.Lambda j' t) :
    ((a.dLambda e w).symm x).log = (a.d e).symm x.log := rfl

@[simp] lemma u_symm_dLambda (x : G'.Lambda j' t) : ((a.dLambda e w).symm x).u = x.u := rfl

@[simp] lemma dLambda_incl (v : G.lattice s) :
    a.dLambda e w (Lambda.incl _ _ _ v) = Lambda.incl _ _ _ (a.dZ e v) := rfl

lemma d_comparison :
    (a.d e) ∘ Lambda.comparison G j s =
      Lambda.comparison G' j' t ∘ (a.dLambda e w).baseChange ℤ ℂ _ _ := by
  funext x
  simp only [Function.comp_apply]
  induction x with
  | tmul _ _ => simp [LinearEquiv.baseChange_tmul]
  | add _ _ x y => simp [x,y]

include a e w in
lemma bijective_comparison_iff :
    Function.Bijective (Lambda.comparison G j s) ↔
      Function.Bijective (Lambda.comparison G' j' t) := by
  rw [← (a.d e).bijective.of_comp_iff', d_comparison _ _ w]
  exact Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)

end Cart

namespace Cart

variable {a : Cart u G G'} {b : Cart u H H'} {f : G ⟶ H} {f' : G' ⟶ H'}

lemma Comm.dZ (h : a.Comm b f f') (e : u.pt s = t) (v : G.lattice s) :
    b.dZ e (f.dZ s v) = f'.dZ t (a.dZ e v) :=
  Subtype.ext (h.d e v)

lemma Comm.dZ_liftZ {E : G.VecExt} {E' : G'.VecExt}
    {c : Cart u E.total E'.total}
    (h : c.Comm a E.p E'.p) (e : u.pt s = t) (v : G.lattice s) :
    c.dZ e (E.liftZ s v) = E'.liftZ t (a.dZ e v) :=
  (E'.bijective_dZ t).injective (by rw [← h.dZ, E.dZ_liftZ, E'.dZ_liftZ])

lemma Comm.dQ (h : a.Comm b f f') (e : u.pt s = t) (v : G.latticeQ s) :
    b.dQ e (f.dQ s v) = f'.dQ t (a.dQ e v) :=
  Subtype.ext (h.d e v)

lemma Comm.dQ_liftQ {E : G.VecExt} {E' : G'.VecExt}
    {c : Cart u E.total E'.total}
    (h : c.Comm a E.p E'.p) (e : u.pt s = t) (v : G.latticeQ s) :
    c.dQ e (E.liftQ s v) = E'.liftQ t (a.dQ e v) :=
  (E'.bijective_dQ t).injective (by rw [← h.dQ, E.dQ_liftQ, E'.dQ_liftQ])

omit [ExpTheory] in
lemma Comm.lift {E : G.VecExt} {E' : G'.VecExt} {F : H.VecExt} {F' : H'.VecExt}
    {c : Cart u E.total E'.total} {d : Cart u F.total F'.total}
    (h : a.Comm b f f') (hc : c.Comm a E.p E'.p) (hd : d.Comm b F.p F'.p)
    (hE : E.Universal) (hE' : E'.Universal) :
    c.Comm d (hE.lift F f) (hE'.lift F' f') := by
  rw [comm_iff_liftMap]
  apply hE.eq_lift
  rw [← hd.liftMap_eq, liftMap_comp, hE'.lift_p, (hc.comp h).liftMap_eq]

lemma universal_iff [UVETheory] {E : G.VecExt} {E' : G'.VecExt}
    (c : Cart u E.total E'.total) (h : G.Semi) (h' : G'.Semi) (s : (Sp k).pt ℂ) :
    E.Universal ↔ E'.Universal := by
  rw [E.universal_iff_balanced h s, c.balanced_iff rfl, E'.universal_iff_balanced h' (u.pt s)]

end Cart

namespace VecExt

variable (E : G'.VecExt)

lemma dZ_back_liftZ (a : Cart u G G') (e : u.pt s = t) (v : G.lattice s) :
    (E.total.cart u).dZ e ((E.back a).liftZ s v) = E.liftZ t (a.dZ e v) :=
  Cart.Comm.dZ_liftZ (E := E.back a) (E' := E) (E.comm_back_p a) e v

lemma dZ_baseChange_liftZ (e : u.pt s = t) (v : (G'.baseChange u).lattice s) :
    (E.total.cart u).dZ e ((E.baseChange u).liftZ s v) =
      E.liftZ t ((G'.cart u).dZ e v) :=
  E.dZ_back_liftZ (G'.cart u) e v

lemma dQ_back_liftQ (a : Cart u G G') (e : u.pt s = t) (v : G.latticeQ s) :
    (E.total.cart u).dQ e ((E.back a).liftQ s v) = E.liftQ t (a.dQ e v) :=
  Cart.Comm.dQ_liftQ (E := E.back a) (E' := E) (E.comm_back_p a) e v

lemma dQ_baseChange_liftQ (e : u.pt s = t) (v : (G'.baseChange u).latticeQ s) :
    (E.total.cart u).dQ e ((E.baseChange u).liftQ s v) =
      E.liftQ t ((G'.cart u).dQ e v) :=
  E.dQ_back_liftQ (G'.cart u) e v

variable [UVETheory]

lemma universal_back_iff (h : G'.Semi) (a : Cart u G G') (s : (Sp k).pt ℂ) :
    (E.back a).Universal ↔ E.Universal :=
  Cart.universal_iff (E.total.cart u) (h.of_cart a) h s

lemma universal_baseChange_iff (h : G'.Semi) (u : Sp k ⟶ Sp K) (s : (Sp k).pt ℂ) :
    (E.baseChange u).Universal ↔ E.Universal :=
  E.universal_back_iff h (G'.cart u) s

variable {E}

lemma Universal.back (hE : E.Universal) (h : G'.Semi) (a : Cart u G G') (s : (Sp k).pt ℂ) :
    (E.back a).Universal := (E.universal_back_iff h a s).mpr hE

lemma Universal.baseChange (hE : E.Universal) (h : G'.Semi) (u : Sp k ⟶ Sp K)
    (s : (Sp k).pt ℂ) : (E.baseChange u).Universal :=
  (E.universal_baseChange_iff h u s).mpr hE

/-- Any Cartesian identification lifts to universal extensions. -/
lemma Universal.exists_cart {F : G.VecExt} (hE : E.Universal) (hF : F.Universal)
    (h : G'.Semi) (a : Cart u G G') (s : (Sp k).pt ℂ) :
    ∃ b : Cart u F.total E.total, b.Comm a F.p E.p := by
  let hb := hE.back h a s
  let i := hF.iso hb
  let c : Cart u (E.back a).total E.total := E.total.cart u
  use ((Cart.ofIso i).comp c).cast (Category.id_comp _)
  apply Cart.comm_of_pt
  intro R _ x y
  rw [Cart.cast_pt, Cart.comp_pt _ _ (Scheme.pt.pt_id x) rfl, Cart.ofIso_pt,
    ← (show c.Comm a _ _ from E.comm_back_p a).pt]
  exact congrArg _ (congr_pt (hF.iso_p hb).symm y)

end VecExt
end AGp

namespace OneMotive

variable (M : OneMotive K)

omit [AGp.ExpTheory] in
@[simp] lemma rank_baseChange (u : Sp k ⟶ Sp K) : (M.baseChange u).rank = M.rank := by
  change (M.G.baseChange u).dim + (M.semi.A.baseChange u).dim + M.r = _
  simp [rank]

variable (e : u.pt s = t)

def latBaseChange : (M.baseChange u).Lat s ≃ₗ[ℤ] M.Lat t :=
  (M.G.cart u).dLambda e (fun _ => rfl)

@[simp] lemma log_latBaseChange (x : (M.baseChange u).Lat s) :
    (M.latBaseChange e x).log = (M.G.cart u).d e x.log := rfl

@[simp] lemma u_latBaseChange (x : (M.baseChange u).Lat s) :
    (M.latBaseChange e x).u = x.u := rfl

lemma latBaseChange_incl (v : (M.G.baseChange u).lattice s) :
    M.latBaseChange e (AGp.Lambda.incl _ _ _ v) =
      AGp.Lambda.incl _ _ _ ((M.G.cart u).dZ e v) := rfl

namespace VecExt

variable {M} (E : M.VecExt)

lemma d_baseChange_lift (e : u.pt s = t) (x : (M.baseChange u).Lat s) :
    (E.total.cart u).d e ((E.baseChange u).lift s x) = E.lift t (M.latBaseChange e x) := by
  have h : (E.total.cart u).Comm (M.G.cart u) (E.baseChange u).p E.p :=
    AGp.comm_baseChange ..
  apply E.eq_lift
  · rw [← h.d, d_lift, M.log_latBaseChange]
  · erw [← AGp.Cart.pt_exp, (E.baseChange u).exp_lift x, baseChange_u,
      AGp.Cart.pt_ratMap_liftRat, M.u_latBaseChange]

lemma balanced_baseChange_iff (e : u.pt s = t) :
    (E.baseChange u).Balanced s ↔ E.Balanced t :=
  (E.total.cart u).bijective_comparison_iff e (fun _ => rfl)

lemma universal_baseChange_iff [UVETheory] (u : Sp k ⟶ Sp K) (s : (Sp k).pt ℂ) :
    (E.baseChange u).Universal ↔ E.Universal := by
  rw [universal_iff_balanced _ s, E.balanced_baseChange_iff rfl, E.universal_iff_balanced (u.pt s)]

lemma Universal.baseChange [UVETheory] {E : M.VecExt} (hE : E.Universal)
    (u : Sp k ⟶ Sp K) (s : (Sp k).pt ℂ) : (E.baseChange u).Universal :=
  (E.universal_baseChange_iff u s).mpr hE

end VecExt
end OneMotive

end OAI.NumberTheory.Transcendence
