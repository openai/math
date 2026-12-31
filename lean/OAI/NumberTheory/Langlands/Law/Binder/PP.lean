module

public import OAI.NumberTheory.Langlands.Law.Push
import OAI.NumberTheory.Langlands.LawKernel

/-! # Binder calculus -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Binder

open scoped Ac

variable {C A B : Ac.{0}} {x : C}

def image {y : C} (f : Mor y x) : Binder x :=
  ⟨_,_,aid x,f⟩

def meet (V W : Binder x) : Binder x :=
  ⟨_,_,bip.lift V.leg W.leg, bip.map V.var W.var⟩

def join (V W : Binder x) : Binder x :=
  ((V.pull bip.fst).meet (W.pull bip.snd)).push (bip.desc (aid x) (aid x))

variable [Abel A] (V W : Binder x) (F : AF C A)

theorem image_cut {y : C} (f : Mor y x) :
    (image f).cut F = (F.map f).range := by
  simp [image,cut]

theorem meet_cut : (V.meet W).cut F = V.cut F ⊓ W.cut F := by
  unfold cut meet
  dsimp only
  rw [← (F.bipIso V.dst W.dst).hom_monic.pull_push ((F.map _).range),
    ← Mor.seq_pull,AF.bipIso_lift,← Mor.range_seq,F.bipIso_natural,
    (F.bipIso ..).hom_epic.range_seq,bip.range_map]
  ext v
  simp

theorem join_cut : (V.join W).cut F = V.cut F ⊔ W.cut F := by
  have e : F.map (bip.desc (aid x) (aid x)) = (F.bipIso ..).hom ≫ₐ bip.desc (aid _) (aid _) := by
    rw [← F.map_aid,← F.bipIso_desc, IsoA.hom_inv_seq]
  rw [join,push_cut,meet_cut,pull_cut,pull_cut,← F.bipIso_hom_fst,← F.bipIso_hom_snd,
    Mor.seq_pull,Mor.seq_pull,← Mor.pull_inf,e,Mor.seq_push,(F.bipIso ..).hom_epic.push_pull]
  ext v
  simp only [Sb.mem_sup]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,hu.1,_,hu.2,by simp⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨bip.pair a b,by simp [ha,hb],by simp⟩

variable [Measured A]

theorem len_cut :
    (len A).sb (V.cut F) = (len A).rk (F.map (aid x)) + (len A).rk (F.map V.var) -
      (len A).rk (F.map (bip.desc V.leg V.var)) := by
  rw [cut,Length.pull_range,F.map_aid,Length.rk_aid,
    ← F.bipIso_desc, (len A).rk_epic_seq (F.bipIso _ _).inv_epic]

theorem len_scale [Abel B] [Measured B] {F : AF C A} {G : AF C B} {r : ℝ}
    (h : ∀ {x y} (f : Mor x y), (len B).rk (G.map f) = r * (len A).rk (F.map f)) :
    (len B).sb (V.cut G) = r * (len A).sb (V.cut F) := by
  rw [len_cut,len_cut,h,h,h,mul_sub,mul_add]

end OAI.NumberTheory.Langlands.Law.Binder

