module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Odd

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hp : 3 ≤ p.val) (hq : q.val = 2)
include hp hq

lemma apart : q ≠ p := by rintro rfl; omega

omit hp in
lemma odd_period (r : LRes p q) : ∃ n : ℕ, Odd n ∧ r.rho (tau q)^n = 1 := by
  obtain ⟨n,hn,h⟩ := tau_period r
  rw [hq] at hn
  exact ⟨n, Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn), h⟩

lemma dusk_trace (r : LRes p q) : r.tr (tau q) ≠ -2 := by
  obtain ⟨n,hn,h⟩ := odd_period hq r
  intro t
  have e := Two.trace_pow ((Two.det_neg _).trans (det (apart hp hq) r (tau_mem q)))
    (by rw [Matrix.trace_neg, ← Resid.tr, t, neg_neg, Two.t_one] : _ = Two.t 1) n
  rw [hn.neg_pow,h,Matrix.trace_neg,Two.tr_one,one_pow,Two.t_one] at e
  exact two_ne_neg hp e.symm

variable {r : LRes p q} (hs : r.ScalarW)
include hs

lemma dusk_sign {w} (hw : w ∈ wild q) : r.rho w = 1 ∨ r.rho w = -1 :=
  Two.signed (det (apart hp hq) r (wild_le_inertia q hw)) (hs _ hw)

lemma dusk_form {i} (hi : i ∈ inertia q) :
    ∃ a : ℕ, r.rho i = r.rho (tau q)^a ∨ r.rho i = -(r.rho (tau q)^a) := by
  have hc := isClosed_discrete {x | ∃ a : ℕ, x = r.rho (tau q)^a ∨ x = -(r.rho (tau q)^a)}
  refine spread hi (hc.preimage r.continuous) (fun n w hw => ⟨n,?_⟩)
  rcases dusk_sign hp hq hs hw with e|e <;> simp [e]

lemma dusk_comm {i j} (hi : i ∈ inertia q) (hj : j ∈ inertia q) :
    Commute (r.rho i) (r.rho j) := by
  obtain ⟨a,ha⟩ := dusk_form hp hq hs hi
  obtain ⟨b,hb⟩ := dusk_form hp hq hs hj
  have c := Commute.pow_pow_self (r.rho (tau q)) a b
  rcases ha with e|e <;> rcases hb with f|f <;> rw [e,f]
  · exact c
  · exact c.neg_right
  · exact c.neg_left
  · exact c.neg_left.neg_right

lemma dusk_char :
    ∃ f : GLoc q →* Mat (ZMod p), Continuous f ∧ (∀ g, f g = 1 ∨ f g = -1) ∧
      ∀ w ∈ wild q, f w = r.rho w := by
  obtain ⟨n,o,t⟩ := odd_period hq r
  obtain ⟨b,c,_,k,m⟩ := projection q
  let F g := (r.rho (g / b g))^n
  have sign (g) : F g = 1 ∨ F g = -1 := by
    unfold F
    obtain ⟨a,e|e⟩ := dusk_form hp hq hs (m g)
    · left; rw [e,pow_right_comm,t,one_pow]
    · right; rw [e,o.neg_pow,pow_right_comm,t,one_pow]
  have mul g l : F (g*l) = F g * F l := by
    have eq : g*l / b (g*l) = g / b g * (b g * (l / b l) * (b g)⁻¹) := by
      rw [map_mul]; simp [div_eq_mul_inv,mul_assoc]
    have hi := Subgroup.Normal.conj_mem inferInstance _ (m l) (b g)
    have comm := dusk_comm hp hq hs (m g) hi
    unfold F
    rw [eq,map_mul,comm.mul_pow, ← map_pow _ (b g * _ * _), conj_pow,
      map_mul, map_mul, map_pow]
    change F g * (r.rho (b g) * F l * r.rho ((b g)⁻¹)) = F g * F l
    have e : r.rho (b g) * r.rho ((b g)⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases sign l with h|h
    · rw [h,mul_one,e]
    · rw [h,mul_neg_one,neg_mul,e]
  refine ⟨⟨⟨F, by simp [F]⟩,mul⟩,(r.continuous.comp (continuous_id.div' c)).pow n,sign,
    fun w hw => ?_⟩
  change F w = _
  unfold F
  rw [k w (wild_le_inertia q hw),div_one]
  rcases dusk_sign hp hq hs hw with e|e
  · rw [e,one_pow]
  · rw [e,o.neg_pow,one_pow]

lemma dusk_root (ht : ¬r.Tame) :
    ∃ (y : QL q) (a : ℚ_[q]), y ≠ 0 ∧ y ^ 2 = algebraMap _ _ a ∧
      ∀ w ∈ wild q, (r.rho w = 1 ∧ w y = y) ∨ (r.rho w = -1 ∧ w y = -y) := by
  obtain ⟨f,c,sign,e⟩ := dusk_char hp hq hs
  unfold LRes.Tame at ht
  push Not at ht
  obtain ⟨w,hw,hn⟩ := ht
  rw [← e w hw] at hn
  have hn' : w ∉ (IntermediateField.fixedField f.ker).fixingSubgroup := by
    have hc : IsClosed (f.ker : Set (GLoc q)) := isClosed_eq c continuous_const
    have eq := InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker,hc⟩
    change (IntermediateField.fixedField f.ker).fixingSubgroup = f.ker at eq
    rw [eq]; exact hn
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn'
  push Not at hn'
  obtain ⟨x,hx,ne⟩ := hn'
  let y := w x - x
  have pos (g) (hg : f g = 1) : g x = x := (IntermediateField.mem_fixedField_iff _ _).mp hx g hg
  have fw := (sign w).resolve_left hn
  have ww : w (w x) = x := pos (w*w) (by rw [map_mul,fw,neg_one_mul,neg_neg])
  have neg (g) (hg : f g = -1) : g x = w x := by
    apply w.injective
    rw [ww]
    exact pos (w*g) (by rw [map_mul,hg,fw,neg_one_mul,neg_neg])
  have acts (g) : (f g = 1 ∧ g y = y) ∨ (f g = -1 ∧ g y = -y) := by
    unfold y
    rw [map_sub,← AlgEquiv.mul_apply]
    rcases sign g with h|h
    · exact .inl ⟨h, by rw [pos g h, neg _ (by rw [map_mul,h,one_mul,fw])]⟩
    · exact .inr ⟨h, by rw [neg g h, pos _ (by rw [map_mul,h,fw,neg_one_mul,neg_neg]), neg_sub]⟩
  have fix (g : GLoc q) : g (y^2) = y^2 := by
    rcases acts g with h|h
    · rw [map_pow,h.2]
    · rw [map_pow,h.2,neg_sq]
  obtain ⟨a,ha⟩ := gloc_fixed q fix
  exact ⟨y,a,sub_ne_zero.mpr ne,ha.symm,fun w hw => by rw [← e w hw]; exact acts w⟩
