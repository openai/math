module

public import OAI.NumberTheory.Langlands.Low.Door.Tunnel
public import OAI.NumberTheory.Langlands.Low.Door.GenOn
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.CategoryTheory.Langlands.ReductionTensor

/-! # Tunnel generic compatibility -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door.Tunnel

open CategoryTheory.Langlands
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C C' : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C'] [SemTensor C'] [TailTensor C']
  [Subsingleton (Eval C')]
  {A B : Cloud} [A.Central] [B.Central]
  {F : TFun A.N (FB C)} {G : TFun B.N (FB C')}


variable {L : Door A F} {K : Door B G}
  (t : Tunnel L K) {X Y : A.N} {d : ℝ}

lemma gap_wash {u v : Sb (win d (F X))} {hd : 0 < d} (hu : L.On hd u) (hv : L.On hd v) :
    gap (t.wash hd u) (t.wash hd v) = gap u v := by
  rw [gap,gap,← t.inf hu hv]
  exact congrArg₂ (· - ·) (t.soap.size hu) (t.soap.size (hu.inf hv))

variable [GenericKit.{0}] [LengthComplete C] [LengthComplete C']
  {u v : Sb (gen C (F X))}

open Classical in
/-- On recognized cuts, uniquely determined by reduction. -/
def genWash (u : Sb (gen C (F X))) : Sb (gen C' (G (t.e.F X))) :=
  if h : ∃ v, ∀ d hd, genRed d v = t.wash hd (genRed d u) then h.choose else ⊥

lemma genRed_genWash (hu : L.GenOn u) (d) (hd : 0 < d) :
    genRed d (t.genWash u) = t.wash hd (genRed d u) := by
  let s : ∀ c, Sb (win c (G (t.e.F X))) := fun c =>
    if h : 0 < c then t.wash h (genRed c u) else ⊥
  have hs : Saturated s := by
    constructor <;> intro a b h
      <;> obtain ha|ha := lt_or_ge 0 a
      <;> try exact sb_win_nonpos ha ..
    · simp only [s,dite_eq_left ha,dite_eq_left (ha.trans_le h)]
      rw [← t.up_pull (hu b _) ha h, genRed_up]
    · simp only [s,dite_eq_left ha,dite_eq_left (ha.trans_le h)]
      rw [← t.down_push (hu b _) ha h, genRed_down]
  obtain ⟨v,hv⟩ := (genRedIso _).surjective ⟨s,hs⟩
  have ex : ∃ v, ∀ c h, genRed c v = t.wash h (genRed c u) := by
    refine ⟨v,fun c h => ?_⟩
    rw [← genRedIso_apply,hv]
    exact dite_eq_left h
  rw [genWash,dite_eq_left ex]
  exact ex.choose_spec d hd

lemma genOn_genWash (hu : L.GenOn u) : K.GenOn (t.genWash u) := by
  intro d hd
  rw [t.genRed_genWash hu d hd]
  exact t.soap.on (hu d hd)

open Filter

lemma gap_push_genWash {w : Sb (gen C (F Y))} (hu : L.GenOn u) (hw : L.GenOn w) (f : Mor X Y) :
    gap (((gen C').map (G.map (t.e.F.map f))).push (t.genWash u)) (t.genWash w) =
      gap (((gen C).map (F.map f)).push u) w := by
  refine tendsto_nhds_unique (tendsto_gap_push_genRed ..) ((tendsto_gap_push_genRed ..).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [t.genRed_genWash hu d hd, t.genRed_genWash hw d hd]
  have h := t.gap_wash ((hu d hd).push f) (hw d hd)
  rw [t.push (hu d hd)] at h
  exact congrArg (· / d) h.symm

lemma gap_genWash (hu : L.GenOn u) (hv : L.GenOn v) :
    gap (t.genWash u) (t.genWash v) = gap u v := by
  simpa using t.gap_push_genWash hu hv (aid X)

lemma le_genWash (hu : L.GenOn u) (hv : L.GenOn v) :
    t.genWash u ≤ t.genWash v ↔ u ≤ v := by
  rw [← gap_eq_zero,t.gap_genWash hu hv,gap_eq_zero]

lemma genWash_eq (hu : L.GenOn u) {w}
    (h : ∀ d hd, t.wash hd (genRed d u) = genRed d w) : t.genWash u = w := by
  refine (genRedIso _).injective (Subtype.ext (funext fun d => ?_))
  obtain hd|hd := lt_or_ge 0 d
  · rw [genRedIso_apply, genRedIso_apply, t.genRed_genWash hu d hd,h]
  · exact sb_win_nonpos hd ..

lemma genWash_top (X) : t.genWash (⊤ : Sb (gen C (F X))) = ⊤ :=
  t.genWash_eq (L.genOn_top X) fun d hd => by
    rw [genRed_top, genRed_top]; exact t.soap.top hd X

lemma genWash_bot (X) : t.genWash (⊥ : Sb (gen C (F X))) = ⊥ :=
  t.genWash_eq (L.genOn_bot X) fun d hd => by
    rw [genRed_bot, genRed_bot]; exact t.soap.bot hd X

lemma rk_genWash (hu : L.GenOn u) : rk (t.genWash u) = rk u := by
  simpa only [t.genWash_bot, gap, inf_bot_eq,rk_bot,sub_zero] using
    t.gap_genWash hu (L.genOn_bot _)

lemma genWash_tensor {w : Sb (gen C (F Y))} (hu : L.GenOn u) (hw : L.GenOn w) :
    t.genWash (((gen C).map (F.mul X Y).hom).push (u.tensor w)) =
      ((gen C').map (G.map (t.e.F.mul X Y).hom)).push
        (((gen C').map (G.mul _ _).hom).push ((t.genWash u).tensor (t.genWash w))) := by
  refine t.genWash_eq (hu.tensor hw) fun d hd => ?_
  rw [genRed_push (F.mul X Y).hom_isIso.strictMono,
    genRed_push (G.map_isIso (t.e.F.mul X Y).hom_isIso).strictMono,
    genRed_push (G.mul _ _).hom_isIso.strictMono,genRed_tensor,genRed_tensor,
    t.genRed_genWash hu d hd,t.genRed_genWash hw d hd]
  exact t.rectangle (hu d hd) (hw d hd)

lemma genWash_cyl (hu : L.GenOn u) (Y) :
    t.genWash ((genPort F).cyl Y u) =
      ((gen C').map (G.map (t.e.F.mul X Y).hom)).push
        ((genPort G).cyl (t.e.F Y) (t.genWash u)) := by
  refine t.genWash_eq (hu.cyl Y) fun d hd => ?_
  have a : genRed d ((genPort F).cyl Y u) = (port F hd).cyl Y (genRed d u) :=
    Porthole.Spec.cyl (genSpec F hd) u Y
  have b : genRed d ((genPort G).cyl (t.e.F Y) (t.genWash u)) =
      (port G hd).cyl (t.e.F Y) (genRed d (t.genWash u)) :=
    Porthole.Spec.cyl (genSpec G hd) _ _
  rw [a, genRed_push (G.map_isIso (t.e.F.mul X Y).hom_isIso).strictMono,b,t.genRed_genWash hu d hd]
  exact t.soap.cyl (hu d hd) Y

variable [LengthComplete A.C]

lemma genWash_sup (hu : L.GenOn u) (hv : L.GenOn v) :
    t.genWash (u ⊔ v) = t.genWash u ⊔ t.genWash v := by
  refine (eq_of_le_of_rk_ge (sup_le ((t.le_genWash hu (hu.sup hv)).mpr le_sup_left)
    ((t.le_genWash hv (hu.sup hv)).mpr le_sup_right)) ?_).symm
  have h := t.gap_genWash hu hv
  rw [gap_eq,gap_eq,t.rk_genWash hv] at h
  rw [t.rk_genWash (hu.sup hv), (sub_left_inj.mp h)]

lemma genWash_inf (hu : L.GenOn u) (hv : L.GenOn v) :
    t.genWash (u ⊓ v) = t.genWash u ⊓ t.genWash v := by
  refine eq_of_le_of_rk_ge (le_inf ((t.le_genWash (hu.inf hv) hu).mpr inf_le_left)
    ((t.le_genWash (hu.inf hv) hv).mpr inf_le_right)) ?_
  have h := t.gap_genWash hu hv
  rw [gap,gap,t.rk_genWash hu] at h
  rw [t.rk_genWash (hu.inf hv), (sub_right_inj.mp h)]

lemma genWash_push (hu : L.GenOn u) (f : Mor X Y) :
    t.genWash (((gen C).map (F.map f)).push u) =
      ((gen C').map (G.map (t.e.F.map f))).push (t.genWash u) := by
  symm; apply eq_of_le_of_rk_ge
  · rw [← gap_eq_zero,t.gap_push_genWash hu (hu.push f),gap_eq_zero]
  · have h := t.gap_push_genWash hu (L.genOn_bot Y) f
    rw [t.genWash_bot,gap,gap,inf_bot_eq,inf_bot_eq,rk_bot,rk_bot] at h
    rw [t.rk_genWash (hu.push f), sub_left_inj.mp h]

lemma genWash_pull (hu : L.GenOn u) (f : Mor Y X) :
    t.genWash (((gen C).map (F.map f)).pull u) =
      ((gen C').map (G.map (t.e.F.map f))).pull (t.genWash u) := by
  apply eq_of_le_of_rk_ge
  · rw [← gap_eq_zero, ← Mor.gap_gc,t.gap_push_genWash (hu.pull f) hu,Mor.gap_gc,gap_eq_zero]
  · have h := t.gap_push_genWash (L.genOn_top Y) hu f
    rw [Mor.gap_gc,Mor.gap_gc,gap,gap,t.rk_genWash (L.genOn_top Y),t.genWash_top,
      top_inf_eq,top_inf_eq] at h
    rw [t.rk_genWash (hu.pull f), sub_right_inj.mp h]

end OAI.NumberTheory.Langlands.Low.Door.Tunnel
