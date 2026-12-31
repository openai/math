module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.NumberTheory.Langlands.PPHom

/-!
# Substitution into PP terms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PPTerm


variable {C : Ac} {V : C → Type*} {W : C → Type*} {Z : C → Type*}
variable {X Y : C}

/-- Term substitution. -/
@[simp]
def bind (f : ∀ {X}, V X → PPTerm W X) {X : C} : PPTerm V X → PPTerm W X
  | var x => f x
  | top => top
  | bot => bot
  | sup s t => sup (bind f s) (bind f t)
  | inf s t => inf (bind f s) (bind f t)
  | map a t => map a (bind f t)
  | pre a t => pre a (bind f t)

@[simp] theorem bind_var_eq (t : PPTerm V X) : t.bind var = t := by
  induction t <;> simp only [bind, *]

theorem bind_bind (f : ∀ {X}, V X → PPTerm W X) (g : ∀ {X}, W X → PPTerm Z X)
    (t : PPTerm V X) : (t.bind f).bind g = t.bind (fun x => (f x).bind g) := by
  induction t <;> simp only [bind, *]

variable {S : RawPP C}

theorem eval_bind (f : ∀ {X}, V X → PPTerm W X) (e : ∀ {X}, W X → S.pred X)
    (t : PPTerm V X) : (t.bind f).eval e = t.eval (fun x => (f x).eval e) := by
  induction t <;> simp only [bind, eval, *]

variable (f : ∀ {X}, V X → W X)

/-- Variable renaming. -/
def rename (t : PPTerm V X) : PPTerm W X := t.bind fun x => var (f x)

@[simp] theorem rename_var (x : V X) : (var x).rename f = var (f x) := by
  simp [rename]

@[simp] theorem rename_top : rename @f (X := X) top = top := by simp [rename]

@[simp] theorem rename_bot : rename @f (X := X) bot = bot := by simp [rename]

@[simp] theorem rename_sup (s t : PPTerm V X) :
    (sup s t).rename f = sup (s.rename f) (t.rename f) := by simp [rename]

@[simp] theorem rename_inf (s t : PPTerm V X) :
    (inf s t).rename f = inf (s.rename f) (t.rename f) := by simp [rename]

@[simp] theorem rename_map (a : Mor X Y) (t : PPTerm V X) :
    (map a t).rename f = map a (t.rename f) := by simp [rename]

@[simp] theorem rename_pre (a : Mor X Y) (t : PPTerm V Y) :
    (pre a t).rename f = pre a (t.rename f) := by simp [rename]

theorem rename_rename (g : ∀ {X}, W X → Z X) (t : PPTerm V X) :
    (t.rename f).rename g = t.rename (fun x => g (f x)) := by
  simp only [rename, bind_bind, bind]

@[simp] theorem rename_id (t : PPTerm V X) :
    t.rename (fun x => x) = t := bind_var_eq t

theorem eval_rename (e : ∀ {X}, W X → S.pred X) (t : PPTerm V X) :
    (t.rename f).eval e = t.eval (fun x => e (f x)) := by
  simp only [rename, eval_bind, eval]

end OAI.NumberTheory.Langlands.PPTerm

universe u

namespace OAI.NumberTheory.Langlands
namespace PPTerm

variable {C D E : Ac.{u}} {V : C → Type*} {W : D → Type*} {Z : E → Type*}
variable (F : AF C D)
variable {X Y : C}

/-- Term substitution along an additive functor on sorts. -/
@[simp]
def bindAlong (f : ∀ {X}, V X → PPTerm W (F X)) {X : C} :
    PPTerm V X → PPTerm W (F X)
  | var x => f x
  | top => top
  | bot => bot
  | sup s t => sup (bindAlong f s) (bindAlong f t)
  | inf s t => inf (bindAlong f s) (bindAlong f t)
  | map a t => map (F.map a) (bindAlong f t)
  | pre a t => pre (F.map a) (bindAlong f t)

variable {S : RawPP D}

theorem eval_bindAlong (f : ∀ {X}, V X → PPTerm W (F X))
    (e : ∀ {X}, W X → S.pred X) (t : PPTerm V X) :
    (t.bindAlong F f).eval e = t.eval (S := S.pull F) (fun x => (f x).eval e) := by
  induction t <;> simp only [bindAlong, eval, *] <;> rfl

variable (f : ∀ {X}, V X → W (F X))

/-- Variable renaming along an additive functor on sorts. -/
def renameAlong (t : PPTerm V X) : PPTerm W (F X) :=
  t.bindAlong F fun x => var (f x)

@[simp] theorem renameAlong_var (x : V X) : (var x).renameAlong F f = var (f x) := by
  simp [renameAlong]

@[simp] theorem renameAlong_top : renameAlong F @f (X := X) top = top := by simp [renameAlong]

@[simp] theorem renameAlong_bot : renameAlong F @f (X := X) bot = bot := by simp [renameAlong]

@[simp] theorem renameAlong_sup (s t : PPTerm V X) :
    (sup s t).renameAlong F f = sup (s.renameAlong F f) (t.renameAlong F f) := by simp [renameAlong]

@[simp] theorem renameAlong_inf (s t : PPTerm V X) :
    (inf s t).renameAlong F f = inf (s.renameAlong F f) (t.renameAlong F f) := by simp [renameAlong]

@[simp] theorem renameAlong_map (a : Mor X Y) (t : PPTerm V X) :
    (map a t).renameAlong F f = map (F.map a) (t.renameAlong F f) := by simp [renameAlong]

@[simp] theorem renameAlong_pre (a : Mor X Y) (t : PPTerm V Y) :
    (pre a t).renameAlong F f = pre (F.map a) (t.renameAlong F f) := by simp [renameAlong]

theorem eval_renameAlong (e : ∀ {X}, W X → S.pred X) (t : PPTerm V X) :
    (t.renameAlong F f).eval e = t.eval (S := S.pull F) (fun x => e (f x)) := by
  simp only [renameAlong, eval_bindAlong, eval]

end PPTerm

theorem RawPP.Hom.app_eval_term {C : Ac} {S T : RawPP C} (h : S.Hom T)
    {V : C → Type*} (e : ∀ {X}, V X → S.pred X) {X} (t : PPTerm V X) :
    h (t.eval e) = t.eval (fun x => h (e x)) := by
  induction t <;> simp_all

end OAI.NumberTheory.Langlands
