module

public import OAI.NumberTheory.ShaFiniteness.Jets.Moving
public import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-! # Fields of definition -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Filter Polynomial

variable {n : ℕ}

namespace Jet

variable {R : Type*} [CommRing R] {T : Type*} [SetLike T R] {S : T} {p q : Jet n R}

def Based (S : T) (p : Jet n R) : Prop := ∀ i, cf i p ∈ S

variable [SubringClass T R]

lemma lift_based : p.Based S ↔ ∃ p' : Jet n S, extend (SubringClass.subtype S) p' = p := by
  constructor
  · intro h; refine ⟨pack (fun i => ⟨_,h i⟩), ?_⟩
    ext; rw [cf_extend, cf_pack]; rfl
  · rintro ⟨p',rfl⟩ i; rw [cf_extend]; exact (cf i p').property

def within (n : ℕ) (S : T) : Subring (Jet n R) :=
  (extend (SubringClass.subtype S)).range.copy {p | p.Based S} (Set.ext fun _ => lift_based)

lemma Based.add (hp : p.Based S) (hq : q.Based S) : (p+q).Based S :=
  (within n S).add_mem hp hq

lemma Based.mul (hp : p.Based S) (hq : q.Based S) : (p*q).Based S :=
  (within n S).mul_mem hp hq

lemma Based.pow (hp : p.Based S) (k) : (p ^ k).Based S :=
  (within n S).pow_mem hp k

lemma based_one (S : T) : (1 : Jet n R).Based S :=
  (within n S).one_mem

lemma based_zero (S : T) : (0 : Jet n R).Based S :=
  (within n S).zero_mem

lemma based_ind (S : T) : (ind : Jet n R).Based S := by
  intro i; rw [cf_ind]; split
  · exact one_mem _
  · exact zero_mem _

lemma based_con {r} (hr : r ∈ S) : (con n r).Based S := by
  intro i; rw [cf_con]; split
  · exact hr
  · exact zero_mem _

lemma Based.subst (hp : p.Based S) (hq : q.Based S) (h : q ^ n = 0) :
    (Jet.subst h p).Based S := by
  rw [subst_apply]
  exact (within n S).sum_mem (fun i _ => (based_con (hp i)).mul (hq.pow i.val))

end Jet

variable {E : Geo} {P Q : Pt} {K : Amb} {f g : FF E}

namespace FF

/-- A function over K. -/
def Based (K : Amb) (f : FF E) : Prop :=
  ∀ s : AutC, Fixes s K → galois s f = f

lemma based_constant {c : ℂ} (hc : c ∈ K) :
    (constant (E := E) c).Based K := by
  intro s hs; rw [galois_constant, hs _ hc]

lemma based_one (K : Amb) : (1 : FF E).Based K := fun _ _ => map_one _

lemma based_zero (K : Amb) : (0 : FF E).Based K := fun _ _ => map_zero _

lemma Based.add (hf : f.Based K) (hg : g.Based K) : (f + g).Based K := by
  intro s hs; rw [map_add, hf s hs, hg s hs]

lemma Based.sub (hf : f.Based K) (hg : g.Based K) : (f - g).Based K := by
  intro s hs; rw [map_sub, hf s hs, hg s hs]

lemma Based.mul (hf : f.Based K) (hg : g.Based K) : (f * g).Based K := by
  intro s hs; rw [map_mul, hf s hs, hg s hs]

lemma Based.div (hf : f.Based K) (hg : g.Based K) : (f / g).Based K := by
  intro s hs; rw [map_div₀, hf s hs, hg s hs]

lemma Based.pow (hf : f.Based K) (n : ℕ) : (f^n).Based K := by
  intro s hs; rw [map_pow, hf s hs]

lemma Based.inv (hf : f.Based K) : f⁻¹.Based K := by
  intro s hs; rw [map_inv₀, hf s hs]

lemma Based.eval (hf : f.Based K) (hP : P ∈ Defined E K) :
    f.eval P ∈ K := mem_iff_fixed.mpr fun s hs => by
  rw [← eval_galois, hf s hs, hP s hs]

lemma Based.shift (hf : f.Based K) (hP : P ∈ Defined E K) :
    (FF.shift P f).Based K := by
  intro s hs; rw [galois_shift, hf s hs, hP s hs]

lemma Based.pull (hf : f.Based K) (d : ℕ) [NeZero d] :
    (FF.pull d f).Based K := by
  intro s hs; rw [galois_pull, hf s hs]

lemma based_x (K : Amb) : (x E).Based K := fun s _ => galois_x s

lemma based_u (K : Amb) : (u E).Based K := fun s _ => galois_u s

lemma based_param (hP : P ∈ Defined E K) : (param E P).Based K := by
  intro s hs; rw [galois_param, hP s hs]

lemma galois_poly (s : AutC) (f : FF E) (p : ℂ[X]) :
    galois s (aeval f p) = aeval (galois s f) (p.map s.toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial k a => simp [← C_mul_X_pow_eq_monomial, FF.algebraMap_eq]

lemma Based.poly (hf : f.Based K) {p : ℂ[X]} (hp : ∀ i, p.coeff i ∈ K) :
    (aeval f p).Based K := by
  intro s hs
  have he : p.map s.toRingHom = p := by ext i; rw [coeff_map]; exact hs _ (hp i)
  rw [galois_poly, he, hf s hs]

end FF

namespace Chart

lemma covariant (s : AutC) (L : Chart E P) (M : Chart E Q)
    (hP : E.auto s P = Q) (ht : galois s L.t = M.t) (n) (f) :
    (M.jet n).get (galois s f) = extend s.toRingHom ((L.jet n).get f) := by
  subst Q
  by_cases hf : Reg f P
  · obtain ⟨p,hp⟩ := L.approx hf n
    rw [L.get_of_approx hp, extend_trunc]
    apply M.get_of_approx
    rw [← ht, ← galois_poly, ← map_sub, van_galois]
    exact hp
  rw [(L.jet n).pole hf, map_zero]
  exact (M.jet n).pole (by simpa)

lemma taylor_galois (s : AutC) (f : FF E) :
    (taylorAt E n (E.auto s P)).get (galois s f) =
      extend s.toRingHom ((taylorAt E n P).get f) :=
  covariant s _ _ rfl (by simp) n f

end Chart

lemma moving_galois (i : Fin n) (s : AutC) (f : FF E) :
    galois s (cf i (moving n f)) = cf i (moving n (galois s f)) := by
  apply galois_eq
  filter_upwards [f.generic_reg] with P hf
  rw [moving_eval _ hf, moving_eval _ (by simpa), Chart.taylor_galois, cf_extend]
  rfl

lemma FF.Based.moving_cf (hf : f.Based K) (i : Fin n) :
    (cf i (moving n f)).Based K := by
  intro s hs; rw [moving_galois, hf s hs]

/-- Jet path based over K. -/
structure Read.Based (K : Amb) (A : Read E P (Jet n ℂ)) : Prop where
  point : P ∈ Defined E K
  get {f : FF E} : f.Based K → (A.get f).Based K

namespace Read

variable {A : Read E P (Jet n ℂ)}

lemma Based.atPoint (h : A.Based K) (hQ : Q ∈ Defined E K) :
    (A.atPoint Q).Based K where
  point := hQ
  get hf := h.get (hf.shift ((Defined E K).sub_mem hQ h.point))

lemma based_constantAt (hP : P ∈ Defined E K) :
    (constantAt E P (Jet n ℂ)).Based K where
  point := hP
  get hf := based_con (hf.eval hP)

lemma Based.move (h : A.Based K) (hf : f.Based K) {m} (i : Fin m) :
    (cf i ((A.move m).get f)).Based K := by
  by_cases hr : f.Reg P
  · rw [cf_move _ hr]; exact h.get (hf.moving_cf i)
  · rw [pole _ hr, map_zero]; exact Jet.based_zero _

end Read

namespace Chart

variable {L : Chart E P}

structure Based (K : Amb) (L : Chart E P) : Prop where
  point : P ∈ Defined E K
  t : L.t.Based K

lemma based_std (hP : P ∈ Defined E K) : (std E P).Based K :=
  ⟨hP, based_param hP⟩

lemma Based.atPoint (h : L.Based K) (hQ : Q ∈ Defined E K) :
    (L.atPoint Q).Based K :=
  ⟨hQ,h.t.shift ((Defined E K).sub_mem h.point hQ)⟩

lemma Based.jet (h : L.Based K) (n) : (L.jet n).Based K where
  point := h.point
  get {f} hf i := by
    refine mem_iff_fixed.mpr fun s hs => ?_
    change s.toRingHom _ = _
    rw [← cf_extend, ← L.covariant s L (h.point s hs) (h.t s hs), hf s hs]

lemma Based.path (h : L.Based K) {A : Read E P (Jet n ℂ)} (ha : (A.get L.t).Based K) :
    A.Based K where
  point := h.point
  get hf := by
    rw [← L.via_get A]
    exact ((h.jet n).get hf).subst ha (A.nil L.van)

end Chart
end OAI.NumberTheory.ShaFiniteness.Jets
