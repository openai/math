module

public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.TFun.Frame.CartSquare
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Wire transport in frames

An embedding over a tensor functor coerces cuts through any choice of frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.EmbOver

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]
  {S : WireSys C} {T : WireSys D} {F : TFun C D}
  (e : S.EmbOver F T)
  {A B : C} {X Y : D} (a : F.Frame A X) (b : F.Frame B Y)

/-- Send cuts through the frame. -/
def frame (p : S.pred A) : T.pred X := T.map a.iso.inv (e p)

@[simp] theorem frame_refl (p : S.pred A) : e.frame (.refl F A) p = e p := T.map_aid _

@[simp] theorem frame_bot : e.frame a ⊥ = ⊥ := by rw [frame, e.app_bot, T.map_bot]

@[simp] theorem frame_top : e.frame a ⊤ = ⊤ := by rw [frame, e.app_top, T.map_inv_top]

@[simp] theorem frame_sup (p q : S.pred A) : e.frame a (p ⊔ q) = e.frame a p ⊔ e.frame a q := by
  simp only [frame, e.app_sup, T.map_sup]

@[simp] theorem frame_inf (p q : S.pred A) : e.frame a (p ⊓ q) = e.frame a p ⊓ e.frame a q := by
  simp only [frame, e.app_inf, T.map_inv_inf]

theorem frame_injective : Function.Injective (e.frame a) :=
  (T.map_inv_injective _).comp e.injective

@[simp] theorem frame_le_frame {p q : S.pred A} : e.frame a p ≤ e.frame a q ↔ p ≤ q := by
  rw [← inf_eq_left, ← frame_inf, (e.frame_injective a).eq_iff, inf_eq_left]

@[simp] theorem rk_frame (p : S.pred A) : rk (e.frame a p) = rk p :=
  (T.rk_map_hom a.iso.symm _).trans (e.rk_app p)

@[simp] theorem gap_frame (p q : S.pred A) : gap (e.frame a p) (e.frame a q) = gap p q := by
  simp only [gap, ← frame_inf, rk_frame]

@[simp] theorem dist_frame (p q : S.pred A) : dist (e.frame a p) (e.frame a q) = dist p q := by
  simp only [dist_eq_rdist, rdist, gap_frame]

theorem frame_map {f g} (h : a.Lifts b f g) (p : S.pred A) :
    e.frame b (S.map f p) = T.map g (e.frame a p) := by
  rw [frame, frame, e.app_map, T.map_inv_map _ _ h.eq.symm]

theorem frame_pre {f g} (h : a.Lifts b f g) (p : S.pred B) :
    e.frame a (S.pre f p) = T.pre g (e.frame b p) := by
  rw [frame, frame, e.app_pre, T.map_inv_pre _ _ h.eq.symm]

@[simp] theorem frame_prod (p : S.pred A) (q : S.pred B) :
    e.frame (a.sum b) (S.prod p q) = T.prod (e.frame a p) (e.frame b q) := by
  rw [RawPP.prod, frame_inf, frame_pre _ _ _ (a.lifts_fst b), frame_pre _ _ _ (a.lifts_snd b)]
  rfl

theorem frame_graph {f g} (h : a.Lifts b f g) :
    e.frame (a.sum b) (S.graph f) = T.graph g := by
  rw [RawPP.graph, frame_map _ _ _ (a.lifts_aid.lift h), frame_top]; rfl

private theorem frame_tensor (p : T.pred (F A ⊗ₒ F B)) :
    T.map (a.tensor b).iso.inv (T.map (F.mul A B).hom p) =
      T.map (a.iso.inv ⊗ₐ b.iso.inv) p := by
  change T.map ((F.mul A B).inv ≫ₐ _) _ = _
  rw [← T.map_seq, IsoA.hom_inv_seq]
  rfl

@[simp] theorem frame_cyl (p : S.pred A) :
    e.frame (a.tensor b) (S.ten.cyl B p) = T.ten.cyl Y (e.frame a p) := by
  rw [frame, e.app_cyl, frame_tensor]
  exact T.ten.map_cyl _ b.iso.symm _

@[simp] theorem frame_lcyl (q : S.pred B) :
    e.frame (a.tensor b) (S.ten.lcyl A q) = T.ten.lcyl X (e.frame b q) := by
  rw [frame, e.app_lcyl, frame_tensor]
  exact T.ten.map_lcyl a.iso.symm _ _

@[simp] theorem frame_rect (p : S.pred A) (q : S.pred B) :
    e.frame (a.tensor b) (S.ten.rect p q) = T.ten.rect (e.frame a p) (e.frame b q) := by
  rw [TensorPP.rect, frame_inf, frame_cyl, frame_lcyl]; rfl

/-- Surjectivity everywhere. -/
def FrameOnto : Prop := ∀ A : C, Function.Surjective (e.app (X := A))

variable (he : e.FrameOnto)

theorem frame_surjective (he : e.FrameOnto) : Function.Surjective (e.frame a) := by
  intro p
  obtain ⟨q, h⟩ := he A (T.map a.iso.hom p)
  exact ⟨q, by rw [frame, h, T.map_inv_hom]⟩

/-- Transport equivalence. -/
def frameIso (he : e.FrameOnto) : S.pred A ≃o T.pred X where
  toEquiv := Equiv.ofBijective (e.frame a) ⟨e.frame_injective _, e.frame_surjective a he⟩
  map_rel_iff' := e.frame_le_frame a

@[simp] theorem frameIso_apply (p : S.pred A) : e.frameIso a he p = e.frame a p := rfl

@[simp] theorem symm_frame (p : S.pred A) :
    (e.frameIso a he).symm (e.frame a p) = p := (e.frameIso a he).symm_apply_apply p

@[simp] theorem frame_symm (p : T.pred X) :
    e.frame a ((e.frameIso a he).symm p) = p := (e.frameIso a he).apply_symm_apply p

end OAI.NumberTheory.Langlands.WireSys.EmbOver
