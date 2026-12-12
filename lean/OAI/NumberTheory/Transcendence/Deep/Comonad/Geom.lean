module

public import OAI.NumberTheory.Transcendence.Deep.Comonad.Algebra
public import OAI.NumberTheory.Transcendence.Geo.Topos.Geom

/-!
# Functoriality across sites of the Godement comonad

We construct the maps `gMap` that move germs through a geometric morphism,
and prove compatibility with the comonad structure, coalgebras, base change,
and algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site (G)
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}

/-- Pull a germ at `f p` back to a germ at `p`. -/
def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.over U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])

theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.over U).coact p x) := rfl

theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.over U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.over U).coact_good hu, G.map_germ]

@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.over U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]

theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]

theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩

@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]

theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good x
  simp [f.gMap_germ_good _ hu]

theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.over U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _

theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])

theorem id_gMap (q : T.pt) (a : G A q) : (id T).gMap (p := q) a = a := by
  induction a using G.inductionOn with | _ U s x =>
  exact (id T).gMap_germ_good s (T.chart_good_id U) x

theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.over U) p x)

@[to_additive (attr := simp)]
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)

@[to_additive (attr := simp)]
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b

@[to_additive (attr := simp)]
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a

@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b

/-! ## Germ maps over a geometric morphism -/

variable {X : S.pt → Type*} {Y : S.pt → Type*}

/-- First pull back along `f`, then apply `m` to each stalk. -/
def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)

variable (m : ∀ p, A (f p) → X p)

theorem gOver_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gOver m (G.germ s x) =
    G.map (fun q y => m q (s (f q) y)) ((f.over U).coact p x) := by
  rw [gOver, gMap_germ, G.map_map]

@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]

theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..

theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]

@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]

theorem dup_gOver (a : G A (f p)) :
    (f.gOver m a).dup = f.gOver (fun _ => f.gOver m) a.dup := by
  rw [gOver, G.dup_map, dup_gMap, G.map_map]; rfl

theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap

theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]

theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm

theorem id_gOver (k : ∀ q, A q → B q) (p : T.pt) (a : G A p) :
    (id T).gOver (p := p) (A := A) k a = G.map k a :=
  congrArg _ (id_gMap p a)

theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]

@[to_additive]
def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)

@[to_additive] theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl

def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)

theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl

end Geom

@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p

@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x

end OAI.NumberTheory.Transcendence
