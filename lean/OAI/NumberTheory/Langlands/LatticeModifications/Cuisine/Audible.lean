module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Airing
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Guardian.Visa
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Eddy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dichotomy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Payment traffic

Through the wage, with permission via the unary guardian. On
zero-label pulses fee is unchanged; matching then follows from traffic
and preservation of meals.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {s : Station I}

namespace Wage
variable {p : Lamps M} {w : Wage s.U p Z}
  {x x' : Qty} {b b' : ℚ} {a a' : Batch M.N} {v v' : I → Qty} {m m' : I → Marker} {c c' : ℝ}

lemma Even.through (e : w.Even s) (h : w.Seats s)
    (pose : w.pose x b) (A : Swell M s x a v m c) (B : Swell M s x' a' v' m' c')
    (u : x = x') (d : b = b') {f : Mor (meal s.U p a) (meal s.U p a')}
    (r : w.Accord x b x' b' f) (z : f.IsIso) :
    w.Match x b x' b' f := by
  subst x'; subst b'
  obtain ⟨vol,H⟩ := h.worth
  by_cases n : vol x = 0
  · have o : IsZeroA _ := len_faithful _ _ ((H.price B).trans (by rw [n,mul_zero]))
    have vac (r t : Sb (meal s.U p a')) : r ≤ t := by
      intro v _
      rw [o.all_eq_zero v]
      exact t.zero_mem
    exact ⟨r.src,r.tgt,z,fun _ => le_antisymm (vac ..) (vac ..),le_antisymm (vac ..) (vac ..)⟩
  · have u := (len _).isIso z
    rw [H.price A,H.price B] at u
    obtain rfl := mul_right_cancel₀ n u
    exact e pose A B r z

lemma Seats.level (h : w.Seats s)
    (pose : w.pose x b) (A : Swell M s x a v m c) (B : Swell M s x' a' v' m' c')
    (u : x = x') (d : b = b') (le : ∀ᶠ i in s.U.f, v i ≤ v' i) (t : Tape M a a') :
    w.Tick false x b x' b' (mealMap s.U p t) := by
  subst x'; subst b'
  exact tick_no ((h.same pose A B le t).accord (h.full pose A) (h.full pose B))

end Wage

omit [Serre.Available] in
private lemma watch_mono (j : Watch M) : Monotone j.width := by
  rcases j with _|⟨_|_,_,_⟩
  · exact monotone_id
  · exact monotone_const.add monotone_id
  · exact monotone_id.add monotone_const

namespace Ambo.Airs

variable {j : Ambo M D} {e : Edict M D ι} {o : Office M D} {w : Wage s.U o.lamp Z}
variable (h : j.Airs s e o w)
include h

lemma go {x q r k f} (u : j.Visible e w x q) (v : j.Visible e w x r)
    (z : e.program.Go k q r f) :
    (j.dues o w).pass k (x.sheet*q) (x.sheet*r) (f.wl x.sheet.box) := by
  have a := litAt u
  have b := litAt v
  rcases e.dichotomy h.guardian.key.appro.ascending v.1.packet z with d | d
  · rw [h.plays.agree] at d
    change w.Tick _ _ _ _ _ _
    rw [j.watch.turn_same _ _ (d.wl _), MX.wl_zero, j.watch.turn_zero]
    exact Wage.tick_zero _ (h.full a) (h.full b)
  · have w := h.air.tip u v z
    refine ⟨⟨h.full a,h.full b,?_,w.1⟩,fun k => bot_unique (w.2 k)⟩
    refine h.seats.sends a.2.2 (h.swell a).choose_spec b.2.2 (h.swell b).choose_spec
      (watch_mono j.watch (add_le_add le_rfl d.le.1)) ?_ _
    rw [← h.plays.agree]
    exact d.le.2.mono fun _ e => add_le_add (add_le_add le_rfl e) le_rfl

lemma permit :
    (j.dues o w).PermissionAt e (j.face e w) j.stamp where
  go _ _ _ _ _ n c u v q r a b := h.go ⟨⟨c,u,q,a.1⟩,n,a⟩ ⟨⟨c,v,r,b.1⟩,n,b⟩
  level _ _ _ a b t _ := h.seats.level a.2.2 (h.swell a).choose_spec (h.swell b).choose_spec
    (by rw [t]) (by rw [t]) (by rw [t]; exact .of_forall fun _ => le_rfl) _

variable [s.U.CI]

lemma inaudible {x q} (a : j.Visible e w x q) (r : rank M e.st.U q.box = 0) (z) :
    IsZeroA ((j.read o w z).obj (x.sheet*q)) := by
  have m := a.1.ok.hasMass.mul a.1.packet.toParcel
  rw [r,mul_zero, a.2.1] at m
  have u := h.plays.swell (h.dynamic (litAt a) m)
  rw [zero_mul] at u
  have f := h.full (litAt a)
  exact (f.transfer_id z _).symm.trans ((Wage.Accord.id f _).transfer_zero _
    (len_faithful _ _ ((h.seats.worth.choose_spec.price u).trans (zero_mul _))))

lemma pulse {c : Convoy M D 1} (a : e.loom.Candidate c) (b : e.head.lab c.fee = 0)
    {x} (u : ∀ v, j.Visible e w x (c.board.obj v)) (z) :
    (j.read o w z).Exact (c.board.wl x.sheet) := by
  have l := h.guardian.lock b (x := x) (fun v => (u v).1.live) ⊥ ⊤
  have k : e.program.Go false _ _ (c.board.map (bot_le (a := ⊤))) :=
    .invited ⟨.convoy _ a _, a.legal _⟩
  exact Eddy.exact_iff.mpr ((Wage.Even.through h.even h.seats (litAt (u ⊥)).2.2
    (h.swell (litAt (u ⊥))).choose_spec (h.swell (litAt (u ⊤))).choose_spec
    (congrArg _ l.1) (congrArg _ l.2) (h.go (u _) (u _) k).1
    (h.air.pulse _ a b u)).transfer_iso z)

lemma audible
    (climbs : ∀ z, Voyage.Climbs e (j.face e w) j.stamp
      (Voyage.Pivot e (j.face e w) j.stamp (j.read o w z))) :
    j.honest e o w where
  permit := h.permit
  sailing z := {
    fine := h.plays.normal
    via := ⟨_,h.permit,Wage.receipts_read _ _ _ _ z h.plays.agree
      (fun _ => h.full) (fun _ => h.fits)⟩
    rank_zero := fun _ _ b r n c u a => h.inaudible ⟨⟨c,u,b,a.1⟩,n,a⟩ r z
    pulse := fun _ _ b d n c u a => h.pulse b d
      (fun v => ⟨⟨c,u v,b.ok v,(a v).1⟩,n,a v⟩) z
    climbs := climbs z
  }

end Ambo.Airs
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
