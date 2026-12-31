module
import OAI.NumberTheory.Langlands.AF.AFGraph

public import OAI.NumberTheory.Langlands.VitrineSpin
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.WireSys.Pull
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Adding passive arrows without changing an amplification

Pass from a tensor category N to M bijective on objects. Suppose
given an amplification on N for two portholes pulled back from M.
If its base action is *already* an embedding over M, the whole
amplifier extends over M — no requirement on where the added arrows
come from. This handles the extra passive arrows in a centered bench.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

variable {N M C D : Ac.{u}} [Tensor N] [Tensor M] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF M C} {G : AF M D} {p : Porthole F} {q : Porthole G} {J : TFun N M} {X Y : N}

theorem Porthole.pull_wl (p : Porthole F) (J : TFun N M)
    (E) (f : Mor (F (J X)) (F (J Y))) :
    p.active.wl (J E) f ≫ₐ F.map (J.mul E Y).hom =
      F.map (J.mul E X).hom ≫ₐ (p.pull J).active.wl E f := by
  let t : AT (J.toAF.seq ((tLeft (J E)).seq F)) ((tLeft E).seq (J.toAF.seq F)) :=
    ⟨fun X => F.map (J.mul E X).hom, fun u => by
      change F.map (_ ◁ₐ _) ≫ₐ _ = _ ≫ₐ F.map (J.map _)
      rw [← F.map_seq, ← F.map_seq, J.mul_nat_left]; rfl⟩
  apply t.natural_of_graph
  rw [← p.graph_tensor_left]
  exact ((p.sys.pull_lcyl J E _).symm.trans
    ((p.pull J).graph_tensor_left (AF.id _) f E)).le

namespace WireSys.Amplifier

variable {S : Store} {B : ChartBook S} {K : PackOn B N}
    (A : (p.pull J).sys.Amplifier K (q.pull J).sys) {b : p.Emb q}

/-- Base extension data. -/
structure Polish (b : p.Emb q) : Prop where
  bij : Function.Bijective J
  base {X : N} (x : p.sys.pred (J X)) : b x = A.base x

namespace Polish

variable {A} (h : A.Polish b)

/- Multiplication maps transport the lifted *arrow* seen in M. -/
include h in
theorem spin_lifted (i : B.Chart) (f : Mor (J X) (J Y)) :
    A.spin i ((p.pull J).active.wl (K.bat i) (F.map f)) = G.map f := by
  rw [spin_bare]
  apply (J.toAF.seq G).graphSb_inj.mp
  rw [← Porthole.Emb.graph]
  refine (h.base _).symm.trans ?_
  have g := (Porthole.Emb.hom b).wireSb_graph_seq J.toAF (F.map f)
  rw [RawPP.Hom.mapWire_map] at g
  exact g

variable (i : B.Chart) {U V : M}

-- h needed def
private def shut (h : A.Polish b)
    (x : p.sys.pred (J (K.bat i) ⊗ₒ U)) : q.sys.pred U :=
  Equiv.piCongrLeft (fun U => p.sys.pred (J (K.bat i) ⊗ₒ U) → q.sys.pred U)
    (Equiv.ofBijective J h.bij)
    (fun _ x => A.close i (p.sys.map (J.mul ..).hom x)) U x

private theorem shut_at (x : p.sys.pred (J (K.bat i) ⊗ₒ J X)) :
    shut i h x = A.close i (p.sys.map (J.mul ..).hom x) :=
  congrFun (Equiv.piCongrLeft_apply_apply
    (fun U => p.sys.pred (J (K.bat i) ⊗ₒ U) → q.sys.pred U) (Equiv.ofBijective J h.bij)
    (fun _ y => A.close i (p.sys.map (J.mul ..).hom y)) X) x

private theorem shut_map (f : Mor U V) (x) :
    shut i h (p.sys.map (_ ◁ₐ f) x) = q.sys.map f (shut i h x) := by
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  obtain ⟨Y,rfl⟩ := h.bij.surjective V
  rw [shut_at, shut_at]
  change A.close i ((F.map _).push ((F.map _).push x)) = (G.map _).push _
  rw [← Mor.seq_push, ← p.active.wl_passive, p.pull_wl, Mor.seq_push,
    ← A.spin_push, h.spin_lifted]
  rfl

private theorem shut_pre (f : Mor U V) (x) :
    shut i h (p.sys.pre (_ ◁ₐ f) x) = q.sys.pre f (shut i h x) := by
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  obtain ⟨Y,rfl⟩ := h.bij.surjective V
  rw [shut_at, shut_at]
  have sq := p.pull_wl J (K.bat i) (F.map f)
  rw [Active.wl_passive] at sq
  change _ = (G.map _).pull _
  rw [← h.spin_lifted i, spin_pull]
  exact congrArg (A.close i) ((AF.id C).pp.map_hom_pre (F.iso (J.mul ..))
    (F.iso (J.mul ..)) sq x)

private theorem shut_cyl (x : p.sys.pred (J (K.bat i) ⊗ₒ U)) (V : M) :
    shut i h (p.sys.ten.cyl12 V x) = q.sys.ten.cyl V (shut i h x) := by
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  obtain ⟨Y,rfl⟩ := h.bij.surjective V
  apply q.sys.toPP.map_hom_injective (J.mul X Y)
  rw [← shut_map, shut_at, shut_at]
  refine (congrArg (A.close i) ?_).trans (A.close_cyl12 i Y (p.sys.map _ x))
  rw [TensorPP.cyl12, TensorPP.cyl12]
  change _ = p.sys.map (J.map _) (p.sys.map (J.mul ..).hom (p.sys.ten.cyl _ _))
  rw [p.sys.ten.cyl_map]
  simp only [← p.sys.toPP.map_seq, Mor.seq_assoc]
  rw [J.assoc]

private theorem shut_lcyl (x : p.sys.pred U) :
    shut i h (p.sys.ten.lcyl (J (K.bat i)) x) = b x := by
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  rw [shut_at, h.base, ← p.sys.pull_lcyl]
  exact A.close_lcyl _ _

variable {i} {j k : B.Chart}

-- prepend compatibility uses reassociator direction opposite J.assoc
private theorem natural_prepend (t : B.Split i j k) :
    ((K.after J).prepend t (J X)).hom ≫ₐ (J.mul ..).hom =
      J (K.bat i) ◁ₐ (J.mul ..).hom ≫ₐ (J.mul ..).hom ≫ₐ J.map (K.prepend t X).hom := by
  apply (tAssoc (J (K.bat i)) (J (K.bat j)) (J X)).hom_isIso.cancel_left.mp
  erw [PackOn.prepend_hom, Mor.seq_assoc]
  change (tAssoc ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ
    ((J.mul ..).hom ≫ₐ J.map _) ▷ₐ J X ≫ₐ (J.mul ..).hom = _
  rw [IsoA.hom_inv_seq, wr_seq, Mor.seq_assoc, J.mul_nat_right, ← raₐ% J.assoc,
    ← J.map_seq, PackOn.prepend_hom, IsoA.hom_inv_seq]

private theorem shut_install (t : B.Split i j k)
    (x : p.sys.pred (J (K.bat j) ⊗ₒ U)) :
    shut k h ((K.after J).install p.sys t x) = shut j h x := by
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  erw [shut_at, shut_at, ← A.close_install t]
  apply congrArg (A.close k)
  erw [PackOn.install, PackOn.install]
  change _ = p.sys.map (J.map _) ((p.sys.pull J).ten.lcyl _ _)
  rw [pull_lcyl, TensorPP.lcyl_map]
  erw [← p.sys.toPP.map_seq, natural_prepend,
    p.sys.toPP.map_seq, p.sys.toPP.map_seq]
  rfl

private def window (h : A.Polish b) (i : B.Chart) :
    (p.sys.spectate (J (K.bat i)) (A.small i)).Emb q.sys where
  app x := shut i h x
  app_top := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    change shut i h ⊤ = _
    rw [shut_at, p.sys.toPP.map_hom_top]
    exact A.close_top _
  app_bot := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    change shut i h ⊥ = _
    rw [shut_at, p.sys.toPP.map_bot]
    exact A.close_bot _
  app_sup := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    intro x y
    change shut i h (_ ⊔ _) = _
    rw [shut_at, shut_at, shut_at, p.sys.toPP.map_sup]
    exact A.close_sup _ _ _
  app_inf := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    intro x y
    change shut i h (_ ⊓ _) = _
    rw [shut_at, shut_at, shut_at, p.sys.toPP.map_hom_inf]
    exact A.close_inf _ _ _
  app_map := shut_map h i
  app_pre := shut_pre h i
  app_cyl V _ x := shut_cyl h i x V
  rk_app := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    intro x
    rw [shut_at]
    exact (A.rk_close _ _).trans (p.sys.rk_map_hom _ _)

/-- Extended amplifier. -/
def lift (h : A.Polish b) : p.sys.Amplifier (K.after J) q.sys where
  small := A.small
  base := b
  hide := window h
  hide_install t _ x := shut_install h t x
  hide_lcyl i _ x := shut_lcyl h i x

theorem lift_base : h.lift.base = b := Eq.refl _

theorem lift_close (i) (x : p.sys.pred (J (K.bat i) ⊗ₒ J X)) :
    h.lift.close i x = A.close i (p.sys.map (J.mul ..).hom x) :=
  shut_at h i _

theorem full (a : A.Full) : h.lift.Full := by
  intro U y
  obtain ⟨X,rfl⟩ := h.bij.surjective U
  obtain ⟨i,x,rfl⟩ := a (X := X) y
  exact ⟨i,p.sys.map (J.mul (K.bat i) X).inv x,(h.lift_close _ _).trans
    (congrArg (A.close i) (p.sys.toPP.map_hom_inv _ _))⟩

theorem dances {V : ∀ U, Storage S (q.sys.pred U)}
    (d : A.Dances (.id S) (fun X => V (J X))) :
    h.lift.Dances (.id S) V where
  support := by
    intro U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    intro i x
    erw [h.lift_close]
    exact d.support _ _
  equiv := by
    intro m i j t U
    obtain ⟨X,rfl⟩ := h.bij.surjective U
    intro x
    erw [h.lift_close, h.lift_close]
    refine (d.equiv t _).trans (congrArg (A.close j) ?_)
    change p.sys.map (J.map _) (p.sys.map _ _) =
      p.sys.map _ (p.sys.map (J.map (K.ren t).hom ▷ₐ J X) x)
    erw [← p.sys.toPP.map_seq, ← p.sys.toPP.map_seq, J.mul_nat_right]

end Polish
end WireSys.Amplifier

end OAI.NumberTheory.Langlands
