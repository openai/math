module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.RailCart
public import OAI.NumberTheory.Langlands.LatticeModifications.Eye

/-! Rails for the eye. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch Railway

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w : List (Step n E)}
  (c : Mosaic w)

variable (r : MarkRange w a t l)
variable {A : CommAlgCat.{0} k}

open isoJet in
lemma hit (x : chain p k w A) (hx : c.Hits x)
    (j : isoJet p k n E (range a t) A) (h : (src ..).app j = x.src) :
    c.Hits (transport j x (canTransport h (reach r))) := by
  intro e v hv
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro B φ ⟨L,g,eg⟩
  rw [(lat.shrinkHom_map φ).shrink]
  change ((chain ..).map φ (transport ..)).v _ e = shrinkBy _ (((chain ..).map φ (transport ..)).src e)
  simp only [map_transport,← eg,transport_ofGauge,chain.ghost_v,chain.ghost_src]
  exact (congrArg _ (hx.map φ e v hv)).trans ((lat.shrinkHom_ghost e g).shrink ..)

variable (p k)

def tileMotion : (isoJet.gd p k n E (range a t)).Action (c.tileBase ..) where
  act j x h := ⟨(mover p k r).act j x.val h,hit c r x.val x.property j h⟩
  app_act j x h := (mover p k r).app_act j x.val h
  act_map φ j x h := Subtype.ext ((mover p k r).act_map φ j x.val h)
  act_id j x h := Subtype.ext ((mover p k r).act_id j x.val h)
  act_comp i j x e h := Subtype.ext ((mover p k r).act_comp i j x.val e h)

section
omit [Finite E]
def aft : c.tile p k ⟶ chain p k ([] : List (Step n E)) :=
  c.tileBase .. ≫ chain.nil ..

lemma aft_src : c.aft p k ≫ chain.src .. = c.tileBase .. := by simp [aft]

lemma ends : c.aft p k ≫ chain.ends .. = c.tileChain .. ≫ chain.ends .. :=
  prod.hom_ext (c.aft_src ..) (show c.aft p k ≫ chain.tgt .. = c.tileChain .. ≫ chain.tgt .. from
    by rw [c.tileChain_tgt p k, aft,Category.assoc,chain.tgt_nil]; simp)

lemma aft_pb :
    IsPullback (𝟙 _) (c.aft p k) (c.tileBase ..) (chain.src ..) :=
  .of_horiz_isIso ⟨(Category.id_comp _).trans (c.aft_src ..).symm⟩
end

variable (σ)
variable (a) in
abbrev harbor := pb (c.aft p k) (bounded.path _ _ σ _ a)

def dinghy : Rail σ r.empty (c.iris p k σ l)
    (pb.fst (c.aft p k) (bounded.path _ _ σ _ a)) (c.see _ _ σ a t l) (c.tileMotion p k r) where
  leg := c.aft ..
  motion := by
    let P := c.tileMotion p k r
    have h := c.aft_src p k
    refine ⟨fun x => congrArg (fun i => i.app x) h, fun j x e => ?_⟩
    apply (Space.mono_iff_injective (chain.src ..)).mp inferInstance
    rw [(mover p k r.empty).app_act, ← Space.comp_app,h,P.app_act]
    rfl
  arm := c.stare ..
  cartA := crossover (c.eye_pb ..) (c.ends ..).symm rfl rfl
  stop := pb.snd ..
  cartY := pb.isPullback ..
  node := c.sight _ _ σ r
  cartW := (c.sight_pb ..).flip

variable (a) in
def pier : c.harbor p k σ a ⟶ bounded p k σ w a :=
  cross (pb.isPullback ..) (c.ends ..)

def yacht : Rail σ r (c.iris p k σ l)
    (pb.fst (c.aft p k) (bounded.path _ _ σ _ a)) (c.see _ _ σ a t l) (c.tileMotion p k r) where
  leg := c.tileChain ..
  motion := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  arm := c.lid ..
  cartA := c.eye_pb ..
  stop := c.pier ..
  cartY := cross_cart (pb.isPullback ..) (c.ends ..)
  node := c.glimpse ..
  cartW := (c.views_pb ..).flip

lemma yoke : (c.dinghy p k σ r).Linked (c.yacht p k σ r) :=
  ⟨c.ends .. =≫ prod.snd,rfl,c.sight_root .. =≫ oak.key ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

