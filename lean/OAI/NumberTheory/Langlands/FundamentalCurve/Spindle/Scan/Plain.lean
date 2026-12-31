module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.UFrame.ClosedRange

/-!
# Plain cuts and their translation law (pure PP)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Filter Topology


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Scan

omit [R.NeutralTensor] in
theorem sub_dist {X : Raw U R} (s t : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => dist (s i) (t i)) U.f
      (𝓝 (dist ((rawPlan U R).sub X s) ((rawPlan U R).sub X t))) := by
  simp_rw [Sb.dist_eq]
  exact (U.ranked_transfers _).sbDist _ _ _

variable (D) in
abbrev Path (X : Clear U R) := ∀ i, D.sub.sys.pred (X.rep i)

def showAt (s : Path D X) : Sb (amber U R X) :=
  (rawPlan U R).sub (amber U R X) (fun i => D.sub.incl (s i))

variable {K L K' L' : Sb (amber U R X)} {z : I → TimeGroup G}

theorem plain (h : Moved D z K L) : Plain D K :=
  h.imp fun _ e => e.1

theorem moved_path (s : Path D X) (z) :
    Moved D z (showAt s) (showAt (D := D) (X := X) fun i => D.action.act (z i) (s i)) :=
  ⟨s, rfl, rfl⟩

theorem moved_dist (h : Moved D z K L) (h' : Moved D z K' L') :
    dist L L' = dist K K' := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := h'
  refine tendsto_nhds_unique (sub_dist ..) ((sub_dist ..).congr fun i => ?_)
  exact ((D.action.act (z i)).dist_app ..).symm

theorem moved_inv (h : Moved D z K L) : Moved D z⁻¹ L K := by
  obtain ⟨s,rfl,rfl⟩ := h
  refine ⟨_, rfl, ?_⟩
  simp only [Pi.inv_apply, WireSys.RightAct.act_inv_act]

theorem moved_unique (h : Moved D z K L) (k : Moved D z K L') : L = L' :=
  dist_eq_zero.mp ((moved_dist h k).trans (dist_self _))

theorem moved_turn (h : Plain D K) (z) : Moved D z K (turn D z K) := by
  obtain ⟨s,rfl⟩ := h
  have e : ∃ L, Moved D z (showAt (D := D) (X := X) s) L := ⟨_, moved_path s z⟩
  erw [turn, dite_eq_left e]
  exact e.choose_spec

theorem moved : Moved D z K L ↔ Plain D K ∧ turn D z K = L :=
  ⟨fun h => ⟨plain h, moved_unique (moved_turn (plain h) _) h⟩,
    fun ⟨h,e⟩ => e ▸ moved_turn h _⟩

theorem moved_sup (h : Moved D z K L) (k : Moved D z K' L') :
    Moved D z (K ⊔ K') (L ⊔ L') := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := k
  refine ⟨fun i => s i ⊔ t i, ?_, ?_⟩ <;>
    simp only [RawPP.Hom.app_sup, ULPlan.sub_sup]

theorem moved_inf (h : Moved D z K L) (k : Moved D z K' L') :
    Moved D z (K ⊓ K') (L ⊓ L') := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := k
  refine ⟨fun i => s i ⊓ t i, ?_, ?_⟩ <;>
    simp only [RawPP.Hom.app_inf, ULPlan.sub_inf]

theorem moved_rect {A B : Sb (amber U R Y)} (h : Moved D z K L) (k : Moved D z A B) :
    Moved D z (X := X ⊗ₒ Y) (K.tensor A) (L.tensor B) := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := k
  refine ⟨fun i => D.sub.sys.ten.rect (s i) (t i), ?_, ?_⟩ <;>
    simp only [WireSys.Emb.app_rect, R.wires_rect] <;>
    erw [← ULPlan.sub_tensor] <;> rfl

private theorem push (f : ∀ i, Mor (X.rep i) (Y.rep i)) (h : Moved D z K L) :
    let g := (amber U R).map ((clearPlan U R).map X Y f)
    Moved D z (g.push K) (g.push L) := by
  obtain ⟨s,rfl,rfl⟩ := h
  dsimp only
  rw [amber_map, ← ULPlan.sub_push, ← ULPlan.sub_push]
  refine ⟨fun i => D.sub.sys.map (f i) (s i), ?_, ?_⟩ <;>
    simp only [RawPP.Hom.app_map] <;> rfl

private theorem pull (f : ∀ i, Mor (Y.rep i) (X.rep i)) (h : Moved D z K L) :
    let g := (amber U R).map ((clearPlan U R).map Y X f)
    Moved D z (g.pull K) (g.pull L) := by
  obtain ⟨s,rfl,rfl⟩ := h
  dsimp only
  rw [amber_map, ← ULPlan.sub_pull, ← ULPlan.sub_pull]
  refine ⟨fun i => D.sub.sys.pre (f i) (s i), ?_, ?_⟩ <;>
    simp only [RawPP.Hom.app_pre] <;> rfl

theorem moved_push (f : Mor X Y) (h : Moved D z K L) :
    Moved D z (((amber U R).map f).push K) (((amber U R).map f).push L) := by
  obtain ⟨W,s,g,hs,e⟩ := (clearPlan U R).roof f
  have t := push (X := W) (Y := Y) g (pull s h)
  dsimp only at t
  have p := ((amber U R).map_isIso hs).epic
  rwa [← e, AF.map_seq, Mor.seq_push, Mor.seq_push, p.push_pull, p.push_pull] at t

theorem moved_pull (f : Mor Y X) (h : Moved D z K L) :
    Moved D z (((amber U R).map f).pull K) (((amber U R).map f).pull L) := by
  obtain ⟨W,s,g,hs,e⟩ := (clearPlan U R).roof f
  have t := push (X := W) (Y := Y) s (pull g h)
  dsimp only at t
  have p := ((amber U R).map_isIso hs).epic
  rwa [← e, AF.map_seq, Mor.seq_pull, Mor.seq_pull, p.push_pull, p.push_pull] at t

theorem moved_prod {A B : Sb (amber U R Y)} (h : Moved D z K L) (k : Moved D z A B) :
    Moved D z (X := bip X Y) (K.prod A) (L.prod B) := by
  have t := moved_inf (moved_pull (Y := bip X Y) bip.fst h) (moved_pull bip.snd k)
  rw [← AF.bipIso_hom_fst, ← AF.bipIso_hom_snd, amber_bip,
    IsoA.refl_hom, Mor.aid_seq, Mor.aid_seq] at t
  exact t

variable (D)

theorem moved_top (X : Clear U R) (z) : Moved D z (X := X) ⊤ ⊤ := by
  refine ⟨fun _ => ⊤, ?_, ?_⟩ <;>
    simp only [RawPP.Hom.app_top, ULPlan.sub_top]

theorem moved_fixed (h : ClearCut K) (z) : Moved D z K K := by
  obtain ⟨k, rfl⟩ := h
  have t := moved_push k.incl (moved_top D _ z)
  rw [Mor.push_top, ← (amber_exact U R).sub_range, Sb.range_incl] at t
  exact t

theorem clear_plain (h : ClearCut K) : Plain D K := plain (moved_fixed D h 1)

variable {D}

theorem moved_rk (h : Moved D z K L) : rk K = rk L := by
  obtain ⟨s,rfl,rfl⟩ := h
  refine tendsto_nhds_unique ((U.ranked_transfers _).sb ..)
    (((U.ranked_transfers _).sb ..).congr fun i => ?_)
  exact (D.action.act (z i)).rk_app _

variable (D) [U.CI]

private theorem closed_family {X : Clear U R} {P : I → Type}
    (f : ∀ i, P i → Sb ((amber U R X).rep i)) :
    IsClosed {K | ∃ p : ∀ i, P i, (rawPlan U R).sub (amber U R X) (fun i => f i (p i)) = K} :=
  U.closed_range (fun p : ∀ i, P i => (rawPlan U R).sub (amber U R X) (fun i => f i (p i)))
    (fun i p q => dist (f i p) (f i q))
    (fun p q => sub_dist (X := amber U R X) (fun i => f i (p i)) (fun i => f i (q i)))

theorem closed_plain (X : Clear U R) :
    IsClosed {K : Sb (amber U R X) | Plain D K} :=
  closed_family (X := X) (fun i => D.sub.incl.app (X := X.rep i))

theorem closed_clear (X : Clear U R) :
    IsClosed {K : Sb (amber U R X) | ClearCut K} := by
  simp_rw [clearCut_iff]
  exact closed_family (X := X) fun i => R.nGen.sub (X := X.rep i)

end Scan

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
