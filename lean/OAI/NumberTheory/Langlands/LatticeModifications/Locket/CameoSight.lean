module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locket

/-!
# Common stems on a gear
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Locket

open Set _root_.CategoryTheory AG Space Wall.Mint uBranch SlotLevel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  (D : Locket p k σ n)
variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

lemma cameo_sight
    {A : CommAlgCat.{0} k} (z : D.cameo.space A)
    {I : Type} {x : I → D.H.page p k σ A} {y : I → D.L.page p k σ A}
    (ey : ∀ i, (atlas ..).app (y i) =
      (uGear.snd ..).app ((palette.proj D.seat Unit).app z))
    (ek : ∀ i, (key ..).app (x i) = (key ..).app (y i))
    (hb : ∀ i,
      (marked.piece p k σ D.src D.a).mem ((result ..).app (x i)) ↔
      (marked.piece p k σ D.dst D.a).mem ((result ..).app (y i))) :
    Sight (D.west.f.app z) (D.east.f.app z) y x := by
  let root := (palette.proj D.seat Unit).app z
  refine ⟨fun t b =>
    (D.L.spine p k σ).app t = (uGear.snd ..).app root ∧
    (tagKey ..).app b = (tagKey ..).app t, ?_, ?_⟩
  · intro t i
    constructor
    · intro ty
      have : (marked.piece p k σ D.dst D.a).mem ((result ..).app (y i)) := by
        rw [← ty]
        change (marked.piece ..).mem ((result ..).app t.val.1)
        rw [t.property]
        exact t.val.2.property
      let b : D.H.stem p k σ A := ⟨(x i,⟨_,(hb i).mpr this⟩),rfl⟩
      exact ⟨b,⟨(congrArg (atlas ..).app ty).trans (ey i),
        (ek i).trans (congrArg (key ..).app ty.symm)⟩,rfl⟩
    · rintro ⟨b,⟨a,k₁⟩,bx⟩
      have : (marked.piece p k σ D.src D.a).mem ((result ..).app (x i)) := by
        rw [← bx]
        change (marked.piece ..).mem ((result ..).app b.val.1)
        rw [b.property]
        exact b.val.2.property
      let t' : D.L.stem p k σ A := ⟨(y i,⟨_,(hb i).mp this⟩),rfl⟩
      exact congrArg stemPage.app (piece_ext D.m₂ (y := t') (a.trans (ey i).symm)
        (k₁.symm.trans ((congrArg (key ..).app bx).trans (ek i))))
  · intro t
    have w {d} (hd : palette.Picked z d ()) :
        (D.L.spine p k σ).app (D.spoke.app d) = (uGear.snd ..).app root :=
      (congrArg (·.app d) D.spoke_pb.w).trans (congrArg (uGear.snd ..).app hd.over.symm)
    have k₀ (d : uGear.wheel p k σ D.pre [D.x,D.y] [D.y,D.x] D.post D.a D.t D.l A) :
        (tagKey ..).app (D.spoke.app d) = (tagKey ..).app (D.rim.app d) :=
      congrArg (·.app d) (uGear.spoke_tagKey p k σ D.m₁ D.m₂)
    constructor
    · intro hp
      obtain ⟨d,hd,rfl⟩ := (palette.picked_bank _ D.spoke_pb ..).mp hp
      exact ⟨_,⟨w hd,(k₀ d).symm⟩,(palette.picked_bank ..).mpr ⟨d,hd,rfl⟩⟩
    · rintro ⟨b,⟨a,h⟩,hp⟩
      obtain ⟨d,hd,rfl⟩ := (palette.picked_bank _ D.rim_pb ..).mp hp
      exact (palette.picked_bank ..).mpr ⟨d,hd,
        piece_ext D.m₂ ((w hd).trans a.symm) ((k₀ d).trans h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Locket
