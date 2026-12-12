module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Kubert
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Swap
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Residual

/-!
# The Diophantine projection of the residual tests

Combine:
* torsion coordinates for a short model
* residual matrix tests at 2,3,5
* intersections of the resulting Diophantine conditions.

Consequence: unless we have one of four explicit j-invariants,
one of the three primes works.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Arith Arith.Local

variable {E : EC ℚ} {a b : ℚ} {p : Nat.Primes}

/-- Coordinates from a residual representation. -/
structure Axes (ρ : Res p) where
  x : (Fin 2 → ZMod p) → qbar
  gal (g : GQ) {u} : u ≠ 0 → g (x u) = x (act ρ g u)
  pm {u v} : u ≠ 0 → v ≠ 0 → (x u = x v ↔ u = v ∨ u = -v)

lemma Short.geometric (h : Short E a b) : Short (Switch.geometric E) a b := by
  simpa [Switch.geometric] using h.map (algebraMap ℚ qbar)


lemma coord_map {R : Type} [CommRing R] {E F : EC R} (g : R →+* R)
    (hg : E.map g = F) {P : E.Pt} (h : P.IsAff) :
    (E.mapToPt g hg P).x = g P.x := by
  subst F
  exact h.x_map g

lemma realizeAxes (h : Short E a b) {ρ : Res p} (r : Residual E ρ) :
    ∃ L : Axes ρ, ∀ u, u ≠ 0 → ∃ P : (geometric E).Pt, P.IsAff ∧ p.val • P = 0 ∧
      L.x u = P.x ∧ L.x (u+u) = (2 • P).x := by
  obtain ⟨e,g⟩ := r.mulVec
  let f := ((geometric E).torsion p).subtype.comp e.toLinearMap.toAddMonoidHom
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  have aff {u} (hu : u ≠ 0) : (f u).IsAff :=
    EC.Pt.isAff_iff.mpr (by rw [← map_zero f]; exact fi.ne hu)
  refine ⟨⟨fun u => (f u).x, ?_, ?_⟩, fun u hu => ⟨f u, aff hu, (e u).prop, rfl, ?_⟩⟩
  · intro k u hu
    have eq : (geometric E).mapToPt k.toRingHom (E.map_map_gal k) (f u) =
        f (act ρ k u) := congrArg Subtype.val (g k u)
    rw [← eq]
    exact (coord_map k.toRingHom (E.map_map_gal k) (aff hu)).symm
  · intro u v hu hv
    constructor
    · intro he
      rcases h.geometric.x_eq (aff hu) (aff hv) he with e|e
      · exact .inl (fi e)
      · exact .inr (fi (by rw [map_neg]; exact e))
    · rintro (rfl|rfl)
      · rfl
      · rw [map_neg,(aff hv).x_neg]
  · change (f (u+u)).x = _
    rw [map_add,two_smul]

theorem Short.cubic (h : Short E a b) {ρ : Res p₂} (r : Residual E ρ) :
    Nonempty (Swap.Cubic ρ a b) := by
  obtain ⟨L,f⟩ := realizeAxes h r
  refine ⟨⟨L.x, ?_, ?_, L.gal⟩⟩
  · intro u hu
    obtain ⟨P,hP,ht,e,_⟩ := f u hu
    rw [e]
    exact h.geometric.root hP ht
  · intro u v hu hv n
    rw [Ne, L.pm hu hv, (by decide : ∀ v : Swap.V, -v = v) v, or_self]
    exact n

section Three
variable {ρ : Res p₃}

lemma Axes.sent (L : Axes ρ) {g : GQ} {u v} (hu : u ≠ 0) (hv : v ≠ 0) (m : Off.To ρ g u v) :
    g (L.x u) = L.x v := by
  have n : act ρ g u ≠ 0 := by simpa
  rw [L.gal g hu, L.pm n hv]
  obtain ⟨t,e⟩ := m
  change act ρ g u = _ at e
  rw [e] at n ⊢
  rcases (by decide : ∀ t : ZMod p₃, t = 0 ∨ t = 1 ∨ t = -1) t with rfl|rfl|rfl
  · simp at n
  · simp
  · simp

theorem Short.linePair (h : Short E a b) (r : Residual E ρ) (n : ¬ Sound ρ)
    (hd : ρ.det = cycMod p₃) :
    (∃ x : ℚ, Line3 a b x) ∨ ∃ s w : ℚ, Pair3 a b s w := by
  obtain ⟨L,f⟩ := realizeAxes h r
  have line {u} (hu : u ≠ 0) : Line3 (a:qbar) b (L.x u) := by
    obtain ⟨P,hP,ht,e,_⟩ := f u hu
    rw [e]
    exact h.geometric.line3 hP ht
  rcases tracks_three n hd with ⟨u,hu,m⟩|⟨u,v,hu,hv,h₁,h₂,m⟩
  · obtain ⟨x,hx⟩ := Signs.rational _ (fun g => L.sent hu hu (m g))
    left
    use x
    have l := line hu
    rw [← hx,Line3] at l
    unfold Line3
    exact_mod_cast l
  · have inv (g : GQ) : g (L.x u + L.x v) = L.x u + L.x v ∧
        g (L.x u * L.x v) = L.x u * L.x v := by
      rw [map_add,map_mul]
      rcases m g with k|k
      · rw [L.sent hu hu k.1,L.sent hv hv k.2]; exact ⟨rfl,rfl⟩
      · rw [L.sent hu hv k.1,L.sent hv hu k.2]; exact ⟨add_comm .., mul_comm ..⟩
    obtain ⟨s,hs⟩ := Signs.rational _ (fun g => (inv g).1)
    obtain ⟨w,hw⟩ := Signs.rational _ (fun g => (inv g).2)
    have ne : L.x u ≠ L.x v := by rwa [Ne, L.pm hu hv, or_iff_left h₂]
    have k := (line hu).pair (line hv) ne
    rw [← hs, ← hw] at k
    right
    refine ⟨s,w,?_,?_⟩
    · exact_mod_cast k.sum
    · exact_mod_cast k.prod

end Three

attribute [local instance] Signs.five_prime Signs.order Signs.strict

def Orbit (x y : qbar) : Prop := ∀ g : GQ, IsSquare (cycQ p₅ g) →
  (g x = x ∧ g y = y) ∨ (g x = y ∧ g y = x)

lemma Axes.orbit {ρ : Res p₅} (L : Axes ρ) (n : ¬ Sound ρ) (hd : ρ.det = cycMod p₅) :
    ∃ u ≠ 0, Orbit (L.x u) (L.x (u+u)) := by
  obtain ⟨u,hu,m⟩ := track_five n hd
  refine ⟨u,hu,fun g hg => ?_⟩
  have hd : u+u ≠ 0 := (by decide : ∀ x : Fin 2 → ZMod p₅, x ≠ 0 → x+x ≠ 0) _ hu
  have n : act ρ g u ≠ 0 := by simpa
  have nd : act ρ g (u+u) ≠ 0 := by simpa [-map_add]
  rw [L.gal g hu,L.gal g hd,L.pm n hu,L.pm nd hd,L.pm n hd,L.pm nd hu,map_add]
  obtain ⟨t,e⟩ := m g hg
  change act ρ g u = _ at e
  rw [e] at n ⊢
  rcases (by decide : ∀ t : ZMod p₅, t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2) t with
      rfl|rfl|rfl|rfl|rfl
  · simp at n
  · simp
  · simp
  · right
    constructor
    · left; exact two_smul _ _
    · right; rw [← add_smul, show (2:ZMod p₅)+2 = -1 by decide]; simp
  · right
    constructor
    · right; rw [neg_smul, two_smul]
    · left; rw [← add_smul, show (-2:ZMod p₅)+ -2 = 1 by decide]; simp

lemma Short.pointFive {ρ : Res p₅} (h : Short E a b)
    (r : Residual E ρ) (n : ¬ Sound ρ) (hd : ρ.det = cycMod p₅) :
    ∃ P : (Switch.geometric E).Pt, P.IsAff ∧ 5 • P = 0 ∧ Orbit P.x (2 • P).x := by
  obtain ⟨L,f⟩ := realizeAxes h r
  obtain ⟨u,hu,k⟩ := L.orbit n hd
  obtain ⟨P,hP,ht,e,d⟩ := f u hu
  rw [e,d] at k
  exact ⟨P,hP,ht,k⟩

lemma Orbit.atFive {x y : qbar} (o : Orbit x y) {j : ℚ}
    (h : AtFive (j:qbar) (fiveParam (a:qbar) x y)) :
    ∃ t : Signs.F, AtFive (j:Signs.F) t := by
  have hm : fiveParam (a:qbar) x y ∈ Signs.F := by
    apply Signs.mem_F.mpr
    intro g hg
    rw [show g (fiveParam (a:qbar) x y) = fiveParam (g a) (g x) (g y) from
      map_fiveParam g.toRingHom _ _ _, map_ratCast]
    rcases o g hg with k|k
    · rw [k.1,k.2]
    · rw [k.1,k.2]
      exact fiveParam_symm ..
  refine ⟨⟨_,hm⟩, Signs.F.val.injective ?_⟩
  simp only [map_mul, map_add, map_ofNat, map_pow, map_ratCast]
  exact h

lemma Orbit.ten {x y : qbar} (o : Orbit x y) {t B : qbar}
    (fixed : ∀ g : GQ, g t = t ∧ g B = B)
    (h : Ten (-16) (tenParam B (x-t) (y-t))) : False := by
  have hm : tenParam B (x-t) (y-t) ∈ Signs.F := by
    apply Signs.mem_F.mpr
    intro g hg
    rw [tenParam,map_div₀,map_mul,map_sub,map_sub,(fixed g).1,(fixed g).2]
    rcases o g hg with k|k
    · rw [k.1,k.2]
    · rw [k.1,k.2,mul_comm]
  apply Ten.ne Signs.five.some ⟨_,hm⟩
  apply Signs.F.val.injective
  simp only [map_mul,map_sub,map_pow,map_neg,map_one,map_ofNat]
  exact h

lemma zero_case (h : Short E 0 b)
    {P : (geometric E).Pt} (hP : P.IsAff) (ht : 5 • P = 0) (o : Orbit P.x (2 • P).x) :
    Firm 0 b := by
  have hb : b ≠ 0 := by simpa using h.ne
  refine firm_zero hb fun t e => ?_
  have he : (t:qbar)^3 - 3 * ((0:ℚ):qbar) * t + 2 * b = 0 := by
    simp only [Rat.cast_zero,mul_zero,zero_mul,sub_zero]
    exact_mod_cast e
  have c := h.geometric.cycle hP ht he
  rw [Rat.cast_zero,sub_zero] at c
  have tn : (t:qbar) ≠ 0 := Rat.cast_ne_zero.mpr (fun et => by rw [et] at e; simp [hb] at e)
  have B : 3 * (t:qbar)^2 ≠ 0 := by simp [tn]
  have neg : 16*((3*(t:qbar))^2 - 4*(3*(t:qbar)^2))/(3*(t:qbar)^2) = -16 := by
    rw [div_eq_iff B]; ring
  apply o.ten _ (neg ▸ c.ten B)
  intro g
  simp [map_ratCast,map_ofNat]

structure Outlier (a b j : ℚ) : Prop where
  four : Four j
  first : a ≠ 0
  second : b ≠ 0

theorem alternatives {σ : Res p₃} {τ : Res p₅} (h : Short E a b)
    (r : Residual E σ) (d : σ.det = cycMod p₃)
    (s : Residual E τ) (f : τ.det = cycMod p₅) :
    Sound σ ∨ Sound τ ∨ Firm a b ∨ Outlier a b E.j := by
  refine or_iff_not_imp_left.mpr fun n => or_iff_not_imp_left.mpr fun m => ?_
  obtain ⟨P,hP,ht,o⟩ := h.pointFive s m f
  by_cases ha : a = 0
  · subst a; exact Or.inl (zero_case h hP ht o)
  have j : (geometric E).j = (E.j:qbar) := by
    simp [geometric]
  obtain ⟨t,k⟩ := o.atFive (j ▸ h.geometric.atFive hP ht)
  rcases h.linePair r n d with ⟨x,l⟩|⟨u,v,l⟩
  · have hb := l.second ha
    have lf : Line3 (a:Signs.F) b x := by unfold Line3; exact_mod_cast l
    right
    exact ⟨Intersection.line Signs.five.some k (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
      (by exact_mod_cast h.j_eq) lf,ha,hb⟩
  · left
    exact (Intersection.pair Signs.five.some k ha h.j_eq l).firm h.ne h.j_eq

end OAI.NumberTheory.Transcendence.Modularity.Switch
