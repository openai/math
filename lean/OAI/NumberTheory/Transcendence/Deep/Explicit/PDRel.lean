module

public import OAI.NumberTheory.Transcendence.Geo.Log.DiffSh
public import Mathlib.RingTheory.DividedPowers.DPMorphism

/-!
# Relative log PD differential forms

The differential theory for a map of pre-log rings and a PD ideal on
the target. As for ordinary `rel`, plus unary chain rules for the divided
powers. Also on sheaves with PD varying regularly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
namespace Diff

variable {R A : Type*} [CommRing R] [CommRing A]
variable {B : Prelog R} {P : Prelog A} {f : R →+* A} {I : Ideal A}

namespace PD

def op (d : DividedPowers I) : ℕ → A → A
  | 0 => fun _ => 0
  | n+1 => d n

inductive Chain (d : DividedPowers I) : ∀ n : ℕ, A → (Fin n → A) → (Fin n → A) → Prop
| mk (k : ℕ) {x : A} (hx : x ∈ I) :
   Chain d 1 (op d k x) (fun _ => x) (fun _ => op d (k-1) x)

end PD

/-- Relative log PD differentials. -/
@[implicit_reducible]
def pdRel (φ : B.Hom P f) (d : DividedPowers I) : Diff P where
  const := Set.range f
  logConst := Set.range φ.map
  chain := PD.Chain d
  dd h := by
    cases h with
    | @mk k x hx =>
      exact ⟨fun _ _ => PD.op d (k-1-1) x, fun _ _ => rfl, fun _ => .mk (k-1) hx⟩

namespace PD

variable (φ : B.Hom P f) (d : DividedPowers I)

lemma dx (r) : (pdRel φ d).dx (f r) = 0 := dx_const _ ⟨r,rfl⟩

lemma dlog (m) : (pdRel φ d).dlog (φ.map m) = 0 := dlog_const _ ⟨m,rfl⟩

lemma fromRel : (rel φ).Allows (pdRel φ d) (.id _) :=
  allows_rel (dx φ d) (dlog φ d)

variable {E : Type*} [CommRing E] {M : Type*} [AddCommGroup M] [Module E M] {g : A →+* E}

lemma dpow {δ : A → M} {τ : P.M → M}
    (h : (pdRel φ d).IsDeriv g δ τ) (k : ℕ) {x : A} (hx : x ∈ I) :
    δ (d (k+1) x) = g (d k x) • δ x := by
  have hd := h.chain (.mk (k+2) hx)
  rw [Fin.sum_univ_one] at hd
  exact hd

lemma dx_dpow (k : ℕ) {x : A} (hx : x ∈ I) :
    (pdRel φ d).dx (d (k+1) x) = d k x • (pdRel φ d).dx x :=
  dpow φ d (pdRel φ d).isDeriv k hx

lemma chain (δ : A → M) (h0 : δ 0 = 0) (h1 : δ 1 = 0)
    (hd : ∀ k {x : A}, x ∈ I → δ (d (k+1) x) = g (d k x) • δ x)
    {n u x du} (h : Chain d n u x du) :
    δ u = ∑ i, g (du i) • δ (x i) := by
  cases h with
  | mk k hx =>
    match k with
    | 0 | 1 => simp [op, h0, h1, d.dpow_zero hx]
    | k+2 => simpa [op] using hd k hx

lemma isDeriv {δ : A → M} {τ : P.M → M}
    (h : (rel φ).IsDeriv g δ τ)
    (hd : ∀ k {x : A}, x ∈ I → δ (d (k+1) x) = g (d k x) • δ x) :
    (pdRel φ d).IsDeriv g δ τ :=
  ⟨h.add, h.mul, h.log_mul, h.α, h.const, h.logConst, chain d δ h.zero h.one hd⟩

variable {R' : Type*} [CommRing R'] {B' : Prelog R'} {P' : Prelog E}
variable {f' : R' →+* E} {φ' : B'.Hom P' f'} {J : Ideal E} {e : DividedPowers J}

lemma allows (b : R →+* R') (β : B.Hom B' b) {ψ : P.Hom P' g}
    (hd : d.IsDPMorphism e g)
    (hr : g.comp f = f'.comp b)
    (hm : ψ.map.comp φ.map = φ'.map.comp β.map) :
    (pdRel φ d).Allows (pdRel φ' e) ψ where
  const := by
    rintro _ ⟨r,rfl⟩
    rw [← RingHom.comp_apply, hr, RingHom.comp_apply, dx]
  logConst := by
    rintro _ ⟨m,rfl⟩
    rw [← MonoidHom.comp_apply, hm, MonoidHom.comp_apply, dlog]
  chain := chain d (g := g) (fun x => (pdRel φ' e).dx (g x)) (by simp) (by simp)
    (fun k x hx => by
      rw [← hd.dpow_comp _ hx, ← hd.dpow_comp _ hx]
      exact dx_dpow φ' e k (Ideal.map_le_iff_le_comap.mp hd.ideal_comp hx))

end PD
end Diff

namespace DiffSh

variable {S : Site} {A : RingSh S}

variable {T : Site} {g : Geom S T} {R : RingSh T}
variable {B : PrelogSh R} {P : PrelogSh A} {f : RingSh.Map g R A} {I : ∀ p, Ideal (A p)}

/-- Relative log PD differentials. -/
@[implicit_reducible]
def pdRel (φ : B.Map P f) (d : ∀ p, DividedPowers (I p))
    (h : A.sheets.Open (fun p x => x ∈ I p))
    (hd : ∀ k {V} (s : A.Fam V), A.Good s → (∀ p y, s p y ∈ I p) →
      A.Good (fun p y => d p k (s p y))) : DiffSh P where
  stalk p := Diff.pdRel (φ.stalk p) (d p)
  open_const := f.good.open_range
  open_logConst := φ.good.open_range
  chain_repr {p _ _ _ _} hc := by
    cases hc with
    | @mk k x hx =>
      obtain ⟨U,y,s,hs,e⟩ := h.sub.exists_good (p := p) ⟨x,hx⟩
      let b : A.Fam U := fun q z => (s q z).val
      have hb : A.Good b := hs
      let v (n) : A.Fam U := fun q z => Diff.PD.op (d q) n (b q z)
      have hv : ∀ n, A.Good (v n)
        | 0 => A.sheets.good_zero U
        | n+1 => hd n b hb (fun q z => (s q z).property)
      exact ⟨U,y,_, (fun _ => b), (fun _ => v (k-1)), hv k, fun _ => hb, fun _ => hv _,
        congrArg _ (congrArg Subtype.val e), fun _ => congrArg Subtype.val e,
        fun _ => congrArg _ (congrArg Subtype.val e), fun q z => .mk k (s q z).property⟩

end DiffSh
end OAI.NumberTheory.Transcendence
