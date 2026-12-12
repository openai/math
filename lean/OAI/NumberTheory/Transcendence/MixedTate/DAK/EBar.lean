module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Words
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBMat
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Universal bundles on BMat

`EBar.total`: EG, with right matrix multiplication.
`EBar.base`: BG.

Also functoriality and point versions.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK.EBar

section
variable {G H : Type} [Group G] [Group H] {n : ℕ}

abbrev B := @Words.B
abbrev E (G : Type) := nerve (Codiscrete G)

variable (G) in
def quotient : Codiscrete G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {x y} _ := y.as * x.as⁻¹
  map_id x := mul_inv_cancel _
  map_comp {x y z} _ _ := show _ = z.as * y.as⁻¹ * (y.as * x.as⁻¹) by simp [mul_assoc]

abbrev proj (G : Type) [Group G] : E G ⟶ B G := nerveMap (quotient G)

def vertex {S : Type} (s : (E S) _⦋n⦌) (i : Fin (n+1)) : S := (s.obj i).as

lemma ext {S : Type} {s t : (E S) _⦋n⦌} (h : ∀ i, vertex s i = vertex t i) : s = t :=
  ComposableArrows.ext (fun i => codiscreteEquiv.injective (h i)) (by intros; rfl)

def baseword (s : (E G) _⦋n⦌) : (B G) _⦋n⦌ := (proj G).app _ s

def lift (s : (B G) _⦋n⦌) : (E G) _⦋n⦌ :=
  Codiscrete.functor fun i => Words.segment s (Fin.zero_le i)

lemma recover (s : (E G) _⦋n⦌) (i) :
    Words.segment (baseword s) (Fin.zero_le i) * vertex s 0 = vertex s i :=
  inv_mul_cancel_right (vertex s i) (vertex s 0)

lemma ext' {s t : (E G) _⦋n⦌} (h : baseword s = baseword t)
    (v : vertex s 0 = vertex t 0) : s = t :=
  ext fun i => by rw [← recover s i, h, v, recover]

@[simp] lemma baseword_lift (s : (B G) _⦋n⦌) : baseword (lift s) = s := by
  refine Words.letters_injective (funext fun i => ?_)
  change Words.segment s (Fin.zero_le i.succ) * (Words.segment s (Fin.zero_le i.castSucc))⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul]
  exact s.map_comp (homOfLE (Fin.zero_le i.castSucc))
    (homOfLE (show i.castSucc ≤ i.succ from Nat.le_succ _))

@[simp] lemma vertex_lift (s : (B G) _⦋n⦌) : vertex (lift s) 0 = 1 := s.map_id _

abbrev map (f : G →* H) : B G ⟶ B H := nerveMap f.toFunctor

def twist (f : G →* H) (y : H) : E G ⟶ E H :=
  nerveMap (Codiscrete.functorOfFun (fun x => f x * y))

lemma baseword_twist (f : G →* H) (y : H) (s : (E G) _⦋n⦌) :
    baseword ((twist f y).app _ s) = (map f).app _ (baseword s) := by
  refine Words.letters_injective (funext fun i => ?_)
  change f (vertex s i.succ) * y * (f (vertex s i.castSucc) * y)⁻¹ =
    f (vertex s i.succ * (vertex s i.castSucc)⁻¹)
  simp [mul_assoc]

lemma vertex_twist (f : G →* H) (y : H) (s : (E G) _⦋n⦌) (i) :
    vertex ((twist f y).app _ s) i = f (vertex s i) * y := rfl

lemma twist_proj (f : G →* H) (y : H) :
    twist f y ≫ proj H = proj G ≫ map f :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ (fun s => baseword_twist f y s)

lemma twist_id : twist (MonoidHom.id G) 1 = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ (fun s => ext (fun i => mul_one (vertex s i)))

lemma twist_comp {K : Type} [Group K] (f : G →* H) (y : H) (g : H →* K) (z : K) :
    twist (g.comp f) (g y * z) = twist f y ≫ twist g z :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ (fun s => ext fun i => by
    change _ = g (f (vertex s i) * y) * z
    rw [map_mul, mul_assoc]
    rfl)

end

open Modular.Segre BMat

variable (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι]

@[implicit_reducible] def base : (SmFT k)ᵒᵖ ⥤ SSet where
  obj s := B (GL ι (Func s.unop))
  map f := map (GLMap f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

@[implicit_reducible] def total : (BMat k ι)ᵒᵖ ⥤ SSet where
  obj s := E (GL ι (Func s.unop.base))
  map f := twist (GLMap f.unop.base) f.unop.mat
  map_id _ := twist_id
  map_comp f g := twist_comp (GLMap f.unop.base) f.unop.mat (GLMap g.unop.base) g.unop.mat

def project : total k ι ⟶ (BMat.forget k ι).op ⋙ base k ι where
  app _ := proj _
  naturality _ _ _ := twist_proj ..

variable {ι} {κ : Type} [Fintype κ] [DecidableEq κ]

def baseMap (ρ : Rho ι κ) : base k ι ⟶ base k κ where
  app _ := map (ρ.app _)
  naturality _ _ f := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Words.letters_injective (funext fun _ => (ρ.naturality (RingMap f.unop) _).symm)

def totalMap (ρ : Rho ι κ) : total k ι ⟶ ρ.push.op ⋙ total k κ where
  app _ := twist (ρ.app _) 1
  naturality X Y f := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun s => ext fun i => by
    suffices ρ.app _ (GLMap f.unop.base (vertex s i) * f.unop.mat) * 1 =
        GLMap f.unop.base (ρ.app _ (vertex s i) * 1) * ρ.app _ f.unop.mat from this
    rw [map_mul, mul_one, mul_one, ← ρ.naturality]

lemma project_map (ρ : Rho ι κ) (S : (BMat k ι)ᵒᵖ) :
    (totalMap k ρ).app S ≫ (project k κ).app (ρ.push.op.obj S) =
      (project k ι).app S ≫ (baseMap k ρ).app ((BMat.forget k ι).op.obj S) :=
  twist_proj (ρ.app _) _

variable {k} (ι)

abbrev Point := Discrete Unit

abbrev pt (Y : SmFT k) : SingleObj (GL ι (Func Y)) ⥤ Point :=
  (Functor.const _).obj ⟨()⟩

abbrev ptY (Y : SmFT k) : Point ⥤ SmFT k := (Functor.const _).obj Y

abbrev ptTotal (Y : SmFT k) := (single ι Y).op ⋙ total k ι

abbrev ptBase (Y : SmFT k) := (ptY Y).op ⋙ base k ι

abbrev ptProject (Y : SmFT k) : ptTotal ι Y ⟶ (pt ι Y).op ⋙ ptBase ι Y :=
  Functor.whiskerLeft _ (project k ι)

lemma ptBase_map (Y : SmFT k) {S T : Pointᵒᵖ} (f : S ⟶ T) :
    (ptBase ι Y).map f = 𝟙 (B (GL ι (Func Y))) := rfl

end OAI.NumberTheory.Transcendence.MixedTate.DAK.EBar
