module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch.SmithIron
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmithInflate

/-!
# Refining the source to lift to an arbitrary target model
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
open AG Space _root_.CategoryTheory Portico Crewed Shape

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}
  {M : Model O T} {src : U ⟶ M.space}
  (P : Arch M O' T' src)
  {J : Precision S} {J' : Precision S'}

variable {N : Model O' T'} [HeightModelAPI R.k]

variable {P}

lemma Conducts.lift {w : VHeight (O'.param T')} {h : VHeight M.param}
    (c : P.Conducts w h)
    (model : w.IsModel N.map)
    (target : O'.Valid)
    {L : Layer S} {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}
    (hx : X.Valid) (σ : Shift X v M src)
    (represented : (h.over σ.map.map).Represented) :
    (P.preArch σ).CleanLift N := by
  intro W i ch norm o
  let s := X.param.over (i ≫ v)
  have dense : Dense s.sec.zeroSetᶜ := by
    change Dense (X.param.sec.pull (i ≫ v)).zeroSetᶜ
    rw [QC.Sec.zeroSet_pull, ← Set.preimage_compl, ← X.generic_eq]
    exact hx.dense.preimage o
  let q := i ≫ (P.preArch σ).tgt
  have a : s.Away (O'.param T') q := fun _ x unit => by
    rw [show q.app x = (P.preArch σ).tgt.app (i.app x) from rfl, baseVal]
    exact unit
  have b : s.Away (M.param.over σ.map.map) (i ≫ v) := fun _ x unit => by
    change IsUnit (core.proj R.p _ (M.flexBase.app _))
    rw [shift_base _ σ.unit]
    exact unit
  apply model.lift target.charted ch norm dense a
  have eq : VHeight.pull a w = VHeight.pull b (h.over σ.map.map) := by
    funext A x
    let u := σ.via.app (i.app x.val)
    have e : src.app u = σ.map.map.app ((i ≫ v).app x.val) :=
      congrArg (·.app (i.app x.val)) σ.comm
    have hu : M.param.val (src.app u) ≠ 0 := by rw [e]; exact b.ne A x.2
    exact (c A u hu (a.ne A x.2)).symm.trans (congrArg (h A) (Subtype.ext e))
  rw [eq]
  exact represented.pull b

lemma proof [ChartedAPI R.k] [LiningAPI R]
    [∀ S : Shape R, LandAPI S] [∀ S : Shape R, SwayAPI S] :
    SmithAPI R where
  pre := holds_shift
  inflate g := inflate g
  refineModel := by
    intro S S' O O' T T' M N U src P J J' holds hm hn lo
    obtain ⟨n, ⟨t⟩⟩ := lo
    obtain ⟨L, ample⟩ := hn.ample
    obtain ⟨w, k, -, v, model⟩ := hn.drops_model t
      (L.pull (GD.fromDiscrete _ (𝟙 _)) (fun _ _ h => h)) ample
    obtain ⟨h, c, r⟩ := P.conducts_exists k v.regular
    obtain ⟨_, s, test⟩ := (holds n).exists
    obtain ⟨X, hx, loose, m, l, e, b⟩ := hm.make s
      (c.verdant hm.charted r v) (c.keeps r k test)
    refine ⟨X, m, hx, loose, l, e, ?_⟩
    rintro V j σ rfl
    exact CleanLift.portico
      (c.lift model hn.layer hx.toValid σ b.polarized.represented) hx hn.toValid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
