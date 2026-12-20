module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Back
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.MatchModify

/-!
# Realification commutes with finite shrink

For a `RC.ShortShrink a a₀ i` (constructor `.mk'`) and `l : P.Link a A`.

* `l.shrink` gives a link `a₀` to the modification of `A` by lattices
  `(l.hot v).lat (i (std v.1)).range`.
* Its cold link is unchanged, its hot links `l.shrinkHot` depend only
  on `l.hot v` and the map at v.
* `l.shrink_map`: map of i is identity.
* `l.shrink_bias`: same normalization.
* Acceptance: `Fits.smaller`, `Fits.larger`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X : C.Obj} {X' X₀ : HPrime → H.Obj}
variable {a : R.Bundle X X'} {a₀ : R.Bundle X X₀}
variable {i : ∀ p, X₀ p ⟶ₕ X' p} {s : Scale}

namespace RCPortal.Link
open Filter

variable {A : W.Bundle} (l : P.Link a A) (h : ShortShrink a a₀ i)


abbrev shrinkBases (l : P.Link a A) (i : ∀ p, X₀ p ⟶ₕ X' p) : A.Bases :=
  fun v => (l.hot v).lat (i (std v.1)).range

include h
theorem shrink_off : ∀ v ∉ branches K h.ps, l.shrinkBases i v = A.base v := by
  intro v hv
  rw [mem_branches] at hv
  unfold shrinkBases
  rw [h.off (P.pays _) hv, RC.Heat.Link.lat_top, l.base]

theorem shrink_near : ∀ᶠ v in cofinite, l.shrinkBases i v = A.base v :=
  (Finset.eventually_cofinite_notMem _).mono (l.shrink_off h)

abbrev shrunk (l : P.Link a A) (h : ShortShrink a a₀ i) : W.Bundle :=
  A.modify (l.shrinkBases i) (l.shrink_near h)

variable [W.Sound]

theorem st_fee_shrink [R.Sound] :
    HasSt (a.fee i ⊤) (A.mass - (l.shrunk h).mass) := by
  rw [Bundle.mass_modify_sum _ _ _ _ (l.shrink_off h), sub_add_eq_sub_sub,sub_self,
    zero_sub, ← Finset.sum_neg_distrib]
  refine Eq.mp (congrArg (HasSt (a.fee i ⊤)) ?_) (h.st_fee l.hot)
  refine Finset.sum_congr rfl fun v _ => ?_
  have le : l.shrinkBases i v ≤ (l.hot v).base := (l.hot v).lat_le_base (h.brief v.1)
  rw [gap,inf_eq_right.mpr le,← l.base v,Tower.Lat.idx_eq,← mul_neg,neg_sub]

variable [C.Compact] [R.Graded]

section
variable {d : W.Coat (l.shrunk h).face} (m : P.Link a₀ d.bundle)

theorem bias_shrink_le (e : m.cold = l.cold) :
    m.bias ≤ l.bias := by
  obtain ⟨U,u,k⟩ := m.attain (u:=⊥) (r:=0) (by simp)
  rw [zero_add] at k
  have q := l.bound U (r:=0) (by rw [← e, u]; simp)
  rw [zero_add] at q
  exact (k.le (HasSt.ofReal G _)).mpr ((h.d_le U).trans q)

theorem mass_bias_shrink_le (e : m.cold = l.cold) :
    (l.shrunk h).mass + l.bias ≤ d.bundle.mass + m.bias := by
  obtain ⟨U,u,k⟩ := l.attain A.deg_top
  have q := m.bound U (r:=d.bundle.mass) (by rw [e,u]; exact d.bundle.deg_top.le)
  have t := ((k.sub (l.st_fee_shrink h)).le (HasSt.ofReal G _)).mpr ((h.le_d U).trans q)
  linarith only [t]
end

variable [R.IsFree]

theorem shrinkRed (v : FinPlace K) (U) :
    (l.shrinkHot h v).Models (a₀.red (std v.1) U) (A.red v (l.cold.cut U)) := by
  let s := P.seed a₀ (l.fits.smaller P h) l.cold (l.shrinkHot h)
  have k := (P.link s).sync l v (h.spec (P.pays v.1))
  let B := (P.coat s).bundle
  change B.Sync A (l.cold.map l.cold _) v ((l.shrinkHot h v).map (l.hot v) _) at k
  rw [l.cold.map_id, l.shrinkHot_map h] at k
  have k' : A.Sync B A.obj.id v (A.loc v).id :=
    k.inverse (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have e (u : A.obj.Cut) : A.red v u = B.red v u :=
    le_antisymm (k'.carries (by rw [Stage.Obj.Hom.id_map]))
      (k.carries (by erw [Stage.Obj.Hom.id_map]))
  rw [e]
  exact fun {_ _} hu hv => s.red v U hu hv

def shrinkSeed (l : P.Link a A) (h : ShortShrink a a₀ i) :
    P.Seed a₀ (l.shrunk h).face where
  cold := l.cold
  hot := l.shrinkHot h
  fits := l.fits.smaller P h
  base v := (l.shrinkHot h v).base_of_map (l.hot v) _ (h.brief v.1) (l.shrinkHot_map h v)
  red := l.shrinkRed h

def shrink (l : P.Link a A) (h : ShortShrink a a₀ i) :
    P.Link a₀ (l.shrunk h) where
  toSeed := l.shrinkSeed h
  matchCoat := by
    let m := P.link (l.shrinkSeed h)
    refine Coat.Matches.modify_of_ge _ _ _ _ ?_ (fun v => ?_) ?_
    · rw [← l.cold.map_id]
      exact m.integral l _ h.pole
    · rw [← l.cold.map_id,← l.shrinkHot_map h v]
      exact m.sync l v (h.spec (P.pays v.1))
    · exact le_of_add_le_add_right ((l.mass_bias_shrink_le h m rfl).trans
        (add_le_add_right (l.bias_shrink_le h m rfl) _))


theorem shrink_map (v : FinPlace K) :
    ((l.shrink h).hot v).map (l.hot v) (i (std v.1)) = (A.loc v).id :=
  l.shrinkHot_map h v

theorem shrink_bias : (l.shrink h).bias = l.bias :=
  le_antisymm (l.bias_shrink_le h (d:=(l.shrunk h).coat) (l.shrink h) rfl)
    (le_of_add_le_add_left
      (l.mass_bias_shrink_le h (d:=(l.shrunk h).coat) (l.shrink h) rfl))

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
