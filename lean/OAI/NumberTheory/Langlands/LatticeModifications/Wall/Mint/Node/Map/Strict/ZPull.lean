module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.AG.GD.FF
import OAI.NumberTheory.Langlands.AG.EO.Descent

/-! # Pull along a change of presentation -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Map
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
variable {X Y : Node k} {u : Map X Y}

lemma Strict.dominate (h : u.Strict) (hf : u.map.FF)
    {Z : Node k} (v : Map Z Y) (p : Z.space ⟶ X.space) (e : p ≫ u.f = v.f) :
    ∃ a : Map Z X, (a.trans u).Agrees v ∧ (v.Strict → a.Strict) ∧
      a.f = p ∧ a.map.arr ≫ u.map.arr = v.map.arr := by
  obtain ⟨m,t⟩ := hf.exists_lift v.map p e
  have s : ptMap p ⁻¹' X.cap = ptMap v.f ⁻¹' Y.cap := Set.ext fun _ => by
    unfold Strict at h
    simp [← h, ← e]
  exact ⟨⟨p,m,s ▸ v.sub⟩,⟨.ofEq e t⟩, fun h => s.trans h,rfl,t⟩

variable [ChowBM k] [Biv (Space k)] [EAPI k]

lemma Strict.pull_bij (h : u.Strict) (hf : u.map.FF) (hz : ZarSurj u.f) :
    Function.Bijective u.pull := by
  let v := Y.fromRestrict u.f
  have vs : v.Strict := rfl
  have vb : Function.Bijective v.pull := by
    rw [vs.pull_eq]
    exact EO.pull_restrict hz
  obtain ⟨a,e,_,fa,ea⟩ := h.dominate hf v (𝟙 _) rfl
  constructor
  · intro α β q
    apply vb.injective
    rw [← e.pull_eq,pull_trans,pull_trans,q]
  obtain ⟨b,d,_,fb,eb⟩ := vs.dominate (GD.ff_restrict ..) u (𝟙 _) rfl
  have t : (b.trans a).Agrees (refl X) := by
    have w : (b.trans a).f = 𝟙 _ := by change b.f ≫ a.f = _; rw [fb,fa]; rfl
    refine ⟨.ofEq w ?_⟩
    ext A x
    apply hf.inj (x := X.gd.src.app x) (y := X.gd.tgt.app x)
    · constructor
      · rw [(b.trans a).map.src,w]; rfl
      · rw [(b.trans a).map.tgt,w]; rfl
    · exact ⟨rfl,rfl⟩
    · have q : (b.map.arr ≫ a.map.arr) ≫ u.map.arr = u.map.arr := by
        rw [Category.assoc,ea,eb]
      exact congrArg (fun f => f.app x) q
  intro x
  obtain ⟨y,l⟩ := vb.surjective (a.pull x)
  exact ⟨y, by rw [← d.pull_eq,pull_trans,l,← pull_trans,t.pull_eq,pull_refl]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Map
