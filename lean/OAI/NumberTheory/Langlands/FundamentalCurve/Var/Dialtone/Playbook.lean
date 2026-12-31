module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Duet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Wire

/-!
# The slot oracle
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

namespace Dialtone
variable (R : Dialtone g) (H : House g V C)
open AlignCal

variable {s t : Shape} {H} (b : H.Built)

lemma left (y : Noise) :
    ∃ q, (R.oracle H).Plays .leaf (R.slot y) (fun x => R.pair (x ()) y) q := by
  let T : Script D .leaf (R.slot y) :=
    D.passive _ (R.half y D.B.knot) ⊓ (oneMark D).amplify (R.dot y)
  refine ⟨_, T, .inf (Arc.Anchored.passive ..).formula (.amplify (markFormula D) _), ?_,rfl⟩
  funext x
  obtain ⟨x,rfl⟩ : ∃ y, (fun _ => y) = x := ⟨x (),rfl⟩
  change R.pair x y = ((R.slotPack x).amp _).read (g.star (.leaf x)) _
  rw [pair_eq, Pack.read_inf _ (R.leaf x),read_half,
    Pack.read_amplify _ (R.leaf x) (markFormula D)]
  rfl

lemma braid_pair (x y : Noise) : (tBraid ..).hom.push (R.pair x y) = R.pair y x := by
  suffices e : (tBraid ..).hom.push D.B.knot = D.B.knot by
    rw [pair_eq,pair_eq,(tBraid ..).hom_monic.push_inf,braid_wire,e,Sb.braid_push_tensor]
  rw [Badge.knot,(tBraid ..).hom_monic.push_inf, ← Mor.seq_push, tSymmetry,
    Mor.aid_push,inf_comm]

include b

lemma turn {p q} (e : s.pos ≃ t.pos) (h : (R.oracle H).Plays s E p q) :
    (R.oracle H).Plays t E (p.reindex e) (q.reindex e) := by
  obtain ⟨T,h,rfl,rfl⟩ := h
  let u := ((show Ctx.Iso ⟨s,fun _ => D.B.coin⟩ ⟨t,fun _ => D.B.coin⟩
    from ⟨e,fun _ => rfl⟩).coh (fun i => i)).tensor (.refl E)
  let J (y : t.pos → Noise) : Ctx.Iso ⟨s,y ∘ e⟩ ⟨t,y⟩ := ⟨e,fun _ => rfl⟩
  have hu (y) : u = (House.shuffle D (J y)).tensor (.refl E) :=
    congrArg (·.tensor (.refl E)) ((J y).coh_relabel (fun _ => D.B.coin) (fun j => j))
  refine ⟨_, (h.push u.hom).extend (.ofPanel _ e.toEmbedding), ?_, ?_⟩
  · funext y
    let i := J y
    erw [narrow,Pack.read_extend _ (R.sees _) (g.into_star i.emb),hu y]
    exact ((Pack.route R.slotPack i |>.amp E).read (R.sees _) h).symm
  · funext y
    let i := J y
    erw [wide,WindowPane.extend _ (g.into_star i.emb),hu y]
    exact ((b.turns i E).view _ h).symm

lemma pair_play (E) :
    (R.oracle H).Plays (.pair .leaf .leaf) E
      (fun x => (R.pair (x (.inl ())) (x (.inr ()))).tensor ⊤)
      (fun x => (H.pair (x (.inl ())) (x (.inr ()))).tensor ⊤) := by
  let T : Rule (D.Mat (.pair .leaf .leaf)) _ := D.tie (.inl ()) (.inr ())
  have t := D.anchored_tie (m := D.Mat (.pair .leaf .leaf)) (.inl ()) (.inr ())
  have lab (x : Unit ⊕ Unit → Noise) :
      ∃ u v : Noise, Sum.elim (fun _ => u) (fun _ => v) = x :=
    ⟨x (.inl ()), x (.inr ()),Sum.elim_comp_inl_inr x⟩
  refine ⟨T.amplify ⊤, t.formula.amplify _, ?_, ?_⟩
  · funext x; obtain ⟨u,v,rfl⟩ := lab x
    erw [narrow, Pack.read_amplify _ (R.sees _) t.formula, pair,
      Arc.pattern,D.embroider_pair]
    rfl
  · funext x; obtain ⟨u,v,rfl⟩ := lab x
    erw [wide, b.paint _ _ t.formula, AF.sub_top, House.pair, House.shuttle,
      Arc.pattern,D.embroider_pair]
    rfl

lemma playbook [TensorMeasured C] : (R.oracle H).Playbook where
  pair := R.pair_play b
  left := R.left
  right x := by
    obtain ⟨q,qh⟩ := R.left (H := H) x
    refine ⟨q,?_⟩
    change (R.oracle H).Plays .leaf (R.slot x) _ q
    convert qh using 1
    funext y; exact R.braid_pair x (y ())
  top s E :=
    ⟨_, .full D.scene ..,
      funext fun x => (Pack.read_full _ (R.sees _)).symm,
      funext fun x => (WindowPane.full ..).symm⟩
  bot s E :=
    ⟨_, .bot,
      funext fun x => (Pack.read_bot _ (R.sees _)).symm,
      funext fun x => (WindowPane.bot ..).symm⟩
  meet := by
    rintro s E _ _ _ _ ⟨T,h,rfl,rfl⟩ ⟨U,k,rfl,rfl⟩
    exact ⟨_, h.inf k,
      funext fun x => (Pack.read_inf _ (R.sees _) _ _).symm,
      funext fun x => (WindowPane.inf ..).symm⟩
  sup := by
    rintro s E _ _ _ _ ⟨T,h,rfl,rfl⟩ ⟨U,k,rfl,rfl⟩
    exact ⟨_, h.sup k,
      funext fun x => (Pack.read_sup _ (R.sees _) h k).symm,
      funext fun x => (WindowPane.sup _ _ h k).symm⟩
  push := by
    rintro s E F _ _ f ⟨T,h,rfl,rfl⟩
    refine ⟨_, h.sortHi .bot (_ ◁ₐ f), ?_, ?_⟩
    · funext x
      rw [Families.push,narrow,narrow,(Pack.amp_slides _ f).sortHi (R.sees _) h .bot,
        high, Pack.read_bot _ (R.sees _),sup_bot_eq]
      rfl
    · funext x
      rw [Families.push,wide,wide, ((b.sorts _ f).view _ h .bot).2,high,WindowPane.bot,sup_bot_eq]
      rfl
  pull := by
    rintro s E F _ _ f ⟨T,h,rfl,rfl⟩
    refine ⟨_, .sortLo (.full D.scene ..) h (_ ◁ₐ f), ?_, ?_⟩
    · funext x
      rw [Families.pull,narrow,narrow,
        (Pack.amp_slides _ f).sortLo (R.sees _) (.full D.scene ..) h,
        low, Pack.read_full _ (R.sees _),top_inf_eq]
      rfl
    · funext x
      rw [Families.pull,wide,wide, ((b.sorts _ f).view _ (.full D.scene ..) h).1,
        low, WindowPane.full, top_inf_eq]
      rfl
  join := by
    rintro s t E F _ _ _ _ ⟨T,h,rfl,rfl⟩ ⟨U,k,rfl,rfl⟩
    exact ⟨_, duet_formula h k, (R.narrow_duet h k).symm, (wide_duet b h k).symm⟩
  reindex := R.turn b

end Dialtone
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
