module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import Mathlib.Algebra.Group.Prod

/-!
# Ordinary and logarithmic parts of derivations

We split `D.IsDeriv` into the ordinary derivation condition (including
any chain rules in force), a compatible logarithmic part, and vanishing
on log constants. The compatible logarithmic parts for a given ordinary
derivation are maps into an auxiliary log structure. In particular they
extend uniquely across strict maps.

We also provide API simplifying the case of trivial prelog.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog A} {Q : Prelog B} {D : Diff P}
variable {f : A →+* B} {g : B →+* C}

/-- Keep only the ordinary (not logarithmic) data. -/
def ordinary (D : Diff P) : Diff (triv A) where
  const := D.const
  logConst _ := False
  chain := D.chain
  dd := D.dd

lemma ordinary_allows (D : Diff P) :
    D.ordinary.Allows D (trivHom P (RingHom.id A)) :=
  .of_raw (fun _ h => h) (fun _ => False.elim) (fun _ _ _ _ h => h)

@[simp] lemma triv_dlog (D : Diff (triv A)) (m) : D.dlog m = 0 := D.dlog_one

section

variable {N : Type*} [AddCommGroup N] [Module B N]

lemma triv_ext {D : Diff (triv A)} {u v : D.Omega →ₛₗ[f] N}
    (h : ∀ x, u (D.dx x) = v (D.dx x)) : u = v :=
  omega_ext h (by simp)

@[elab_as_elim]
lemma triv_induction {D : Diff (triv A)} {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w :=
  omega_induction w dx (fun _ => by simpa using dx 0) add smul

structure IsOrd (D : Diff P) (f : A →+* B) (δ : A → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  const {x} : D.const x → δ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/-- Compatible log part; ignores additional relations. -/
structure LogPart (P : Prelog A) (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x

variable {δ : A → N} {τ : P.M → N}

lemma IsOrd.combine (h : D.IsOrd f δ) (l : LogPart P f δ τ)
    (e : ∀ x, D.logConst x → τ x = 0) : D.IsDeriv f δ τ :=
  ⟨h.add,h.mul,l.mul,l.α,h.const,e _,h.chain⟩

lemma IsDeriv.isOrd (h : D.IsDeriv f δ τ) : D.IsOrd f δ :=
  ⟨h.add,h.mul,h.const,h.chain⟩

lemma IsDeriv.logPart (h : D.IsDeriv f δ τ) : LogPart P f δ τ :=
  ⟨h.log_mul,h.α⟩

lemma IsOrd.one (h : D.IsOrd f δ) : δ 1 = 0 := by simpa using h.mul 1 1

lemma LogPart.triv (f : A →+* B) (h : δ 1 = 0) :
    LogPart (triv A) f δ (fun _ => 0) :=
  ⟨fun _ _ => (add_zero _).symm,fun _ => h.trans (smul_zero _).symm⟩

lemma LogPart.one (h : LogPart P f δ τ) : τ 1 = 0 := by simpa using h.mul 1 1

lemma IsOrd.triv {D : Diff (triv A)} (h : D.IsOrd f δ) :
    D.IsDeriv f δ (fun _ => 0) :=
  h.combine (.triv f h.one) (fun _ _ => rfl)

lemma ordinary_isOrd : D.ordinary.IsOrd f δ ↔ D.IsOrd f δ :=
  ⟨fun h => ⟨h.add,h.mul,h.const,h.chain⟩, fun h => ⟨h.add,h.mul,h.const,h.chain⟩⟩

lemma IsOrd.ordinary (h : D.IsOrd f δ) :
    D.ordinary.IsDeriv f δ (fun _ => 0) :=
  (ordinary_isOrd.mpr h).triv

lemma isOrd_of_map (l : D.ordinary.Omega →ₛₗ[f] N)
    (dx : ∀ x, l (D.ordinary.dx x) = δ x) : D.IsOrd f δ :=
  ordinary_isOrd.mp (isDeriv_of_map l dx (τ := fun _ => 0) (by simp)).isOrd

namespace IsOrd

open Multiplicative

def graphSubmonoid (h : D.IsOrd f δ) : Submonoid (A × Multiplicative N) where
  carrier := {x | δ x.1 = f x.1 • toAdd x.2}
  one_mem' := by simpa using h.one
  mul_mem' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ha hb
    change δ x = _ at ha
    change δ y = _ at hb
    change δ (x*y) = f (x*y) • (toAdd a + toAdd b)
    rw [h.mul, ha, hb, smul_add, map_mul, ← mul_smul, ← mul_smul, mul_comm (f y), add_comm]

abbrev graph (h : D.IsOrd f δ) : Prelog A where
  M := h.graphSubmonoid
  α := (MonoidHom.fst ..).comp h.graphSubmonoid.subtype

lemma graph_isLog (h : D.IsOrd f δ) : h.graph.IsLog := by
  intro u
  let w := f (↑u⁻¹) • δ u
  have : δ u = f u • w := by simp [w, ← mul_smul, ← map_mul]
  refine ⟨⟨(u, ofAdd w),this⟩,rfl,?_⟩
  rintro ⟨⟨x,a⟩,ha⟩ e
  change x = u at e
  subst x
  change δ u = f u • toAdd a at ha
  have e : w = toAdd a := by simp [w, ha, ← mul_smul, ← map_mul]
  exact Subtype.ext (Prod.ext rfl (congrArg ofAdd e.symm))

end IsOrd

end

section

variable {N : Type*} [AddCommGroup N] [Module C N] {δ : B → N} {τ : Q.M → N}

lemma LogPart.comp (h : LogPart Q g δ τ) (φ : P.Hom Q f) :
    LogPart P (g.comp f) (fun x => δ (f x)) (fun x => τ (φ.map x)) where
  mul _ _ := by rw [map_mul, h.mul]
  α _ := by rw [RingHom.comp_apply, ← φ.comm, h.α]

namespace IsOrd

open Multiplicative

variable {E : Diff Q} {σ : P.M → N}

def graphHom (h : E.IsOrd g δ)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    P.Hom h.graph f where
  map := {
    toFun := fun x => ⟨(f (P.α x), ofAdd (σ x)), l.α x⟩
    map_one' := Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd l.one)
    map_mul' := fun _ _ => Subtype.ext <| Prod.ext (by simp) (congrArg ofAdd (l.mul _ _)) }
  comm _ := rfl

lemma graphPart (h : E.IsOrd g δ) (k : Q.Hom h.graph (RingHom.id B)) :
    LogPart Q g δ (fun x => toAdd (k.map x).val.2) where
  mul _ _ := by rw [map_mul]; rfl
  α x := by
    have e : (k.map x).val.1 = Q.α x := k.comm x
    rw [← e]
    exact (k.map x).property

lemma exists_logPart (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    (l : LogPart P (g.comp f) (fun x => δ (f x)) σ) :
    ∃ τ, LogPart Q g δ τ ∧ ∀ x, τ (φ.map x) = σ x := by
  refine ⟨_,h.graphPart (s.desc h.graph_isLog (RingHom.id B) (h.graphHom l)), ?_⟩
  intro x
  dsimp only
  rw [s.desc_apply]
  rfl

lemma logPart_ext (h : E.IsOrd g δ) {φ : P.Hom Q f} (s : φ.IsStrict)
    {τ₁ τ₂ : Q.M → N} (l₁ : LogPart Q g δ τ₁) (l₂ : LogPart Q g δ τ₂)
    (e : ∀ x, τ₁ (φ.map x) = τ₂ (φ.map x)) : τ₁ = τ₂ := by
  have k : h.graphHom (f := RingHom.id B) l₁ = h.graphHom (f := RingHom.id B) l₂ :=
    s.ext h.graph_isLog (fun x => Subtype.ext <| Prod.ext rfl <| congrArg ofAdd (e x))
  funext x
  exact congrArg (fun j : Q.Hom h.graph (RingHom.id B) => toAdd (Prelog.Hom.map j x).val.2) k

end IsOrd

lemma isOrd_zero (E : Diff Q) (g : B →+* C) : E.IsOrd g (fun _ => (0 : N)) where
  add _ _ := by simp
  mul _ _ := by simp
  const _ := rfl
  chain _ := by simp

lemma logPart_zero (Q : Prelog B) (g : B →+* C) :
    LogPart Q g (fun _ => (0 : N)) (fun _ => 0) where
  mul _ _ := by simp
  α _ := by simp

lemma LogPart.zero_of_strict {φ : P.Hom Q f} (l : LogPart Q g δ τ) (s : φ.IsStrict)
    (h : ∀ x, δ x = 0) (e : ∀ x, τ (φ.map x) = 0) (m : Q.M) : τ m = 0 := by
  cases funext h
  exact congrFun ((isOrd_zero (abs Q) g).logPart_ext s l (logPart_zero Q g) e) m

lemma IsDeriv.log_ext {E : Diff Q} {δ' : B → N} {τ' : Q.M → N}
    (d : E.IsDeriv g δ τ) (d' : E.IsDeriv g δ' τ') {φ : P.Hom Q f}
    (s : φ.IsStrict) (e : ∀ x, δ x = δ' x) (l : ∀ x, τ (φ.map x) = τ' (φ.map x)) :
    τ = τ' := by
  cases funext e
  exact d.isOrd.logPart_ext s d.logPart d'.logPart l

lemma omega_ext_strict {E : Diff Q} {u v : E.Omega →ₛₗ[g] N}
    {φ : P.Hom Q f} (s : φ.IsStrict) (dx : ∀ x, u (E.dx x) = v (E.dx x))
    (l : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v :=
  omega_ext dx (congrFun ((E.isDeriv.map u).log_ext (E.isDeriv.map v) s dx l))

end

end OAI.NumberTheory.Transcendence.Diff
