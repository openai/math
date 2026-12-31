module

public import OAI.NumberTheory.Langlands.Low.Door.GenOn
public import OAI.NumberTheory.Langlands.Wires.RunPort

/-! # Specialization to recognized windows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

def sub (hd : 0 < d) : (port F hd).sys.Sub where
  mem := L.On hd
  top := L.on_top hd _
  bot := L.on_bot hd _
  sup := On.sup
  inf := On.inf
  map f _ h := h.push f
  pre f _ h := h.pull f
  cyl Y _ _ h := h.cyl Y

lemma sub_pair (hd : 0 < d) (u : (L.sub hd).sys.pred X) :
    L.Pair hd u.val (L.cut hd u.val) :=
  On.pair u.property

def openEmb (hd : 0 < d) : (L.sub hd).sys.Emb (D.R.port hd).sys where
  app u := L.cut hd u.val
  app_top := (L.top hd _).cut
  app_bot := (L.bot hd _).cut
  app_sup u v := (L.sup (L.sub_pair hd u) (L.sub_pair hd v)).cut
  app_inf u v := (L.inf (L.sub_pair hd u) (L.sub_pair hd v)).cut
  app_map f u := (L.push f (L.sub_pair hd u)).cut
  app_pre f u := (L.pull f (L.sub_pair hd u)).cut
  app_cyl Y _ u := (L.cyl Y (L.sub_pair hd u)).cut
  rk_app u := congrArg (· / d) (L.size (L.sub_pair hd u))

lemma pair_openEmb (hd : 0 < d) (u : (L.sub hd).sys.pred X) :
    L.Pair hd u.val (L.openEmb hd u) :=
  L.sub_pair hd u

lemma range_openEmb (hd : 0 < d) (a : Sb (D.W.eval d X)) :
    (∃ u, L.openEmb hd u = (D.R.port hd).tag a) ↔ D.R.SupportsSb ⊥ a := by
  constructor
  · rintro ⟨u,h⟩
    have p := L.pair_openEmb hd u
    rw [h] at p
    exact p.free
  · intro h
    have p := L.pair_back hd h
    exact ⟨⟨_,p.on⟩,p.cut⟩

variable [GenericKit.{0}] [LengthComplete C] [LengthComplete D.C]

def subSpec (hd : 0 < d) : L.genSub.sys.Spec (L.sub hd).sys where
  sp p := ⟨(genSpec F hd).sp p.val,p.property d hd⟩
  sp_bot := (L.sub hd).incl.injective (genSpec F hd).sp_bot
  sp_top := (L.sub hd).incl.injective (genSpec F hd).sp_top
  rk_sp p := (genSpec F hd).rk_sp p.val
  sp_cyl Y _ p := (L.sub hd).incl.injective ((genSpec F hd).sp_cyl Y p.val)
  inc f _ _ h := (genSpec F hd).inc f h

def openSpec (hd : 0 < d) : L.genSub.sys.Spec (D.R.port hd).sys :=
  (L.openEmb hd).spec.comp (L.subSpec hd)

lemma pair_openSpec (hd : 0 < d) (u : L.genSub.sys.pred X) :
    L.Pair hd (genRed d u.val) ((L.openSpec hd).sp u) :=
  L.pair_openEmb hd ((L.subSpec hd).sp u)

end Door
end OAI.NumberTheory.Langlands.Low
