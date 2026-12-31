module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WovenMap

/-!
# Transport of paired panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r s : Reed A) {X : B.R.N}

variable {r s} {q : LieQuotient T.K} {G : (duo T).Sub}
  {p : Profile T.K} {x : r.Pan X} {y : s.Pan X} {Y : B.R.N}

theorem isClosed_paired :
    IsClosed {a : r.Pan X × s.Pan X | r.Paired s q G p a.1 a.2} := by
  convert (r.isClosed_kin s (q := q) (G := G)).inter
      ((isClosed_const (p := Native q p)).inter
        ((isClosed_le (continuous_const (y := r.slot p X)) continuous_fst).inter
         (isClosed_le (continuous_const (y := s.slot (r.turn s p) X)) continuous_snd))) using 1
  ext
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem Permitted.map {m : Motif T X} (hm : Permitted q G m)
    (i : Profile T.K → Profile T.K) (hi : ∀ p, Native q p → Native q (i p))
    (j : (duo T).pred X → (duo T).pred Y) (hj : ∀ x, G.mem x → G.mem (j x)) :
    Permitted q G (m.map i j) := by
  rw [Permitted, Stencil.all_map]
  exact Stencil.All.mono hm (fun _ _ h => ⟨hi _ h.1,hj _ h.2⟩)

theorem Kin.map (h : r.Kin s q G x y)
    {f : r.Pan X → r.Pan Y} {g : s.Pan X → s.Pan Y}
    (hf : Continuous f) (hg : Continuous g)
    (j : (duo T).pred X → (duo T).pred Y) (hj : ∀ x, G.mem x → G.mem (j x))
    (left : ∀ m, r.pan (m.map id j) = f (r.pan m))
    (right : ∀ m, s.pan (m.map id j) = g (s.pan m)) :
    r.Kin s q G (f x) (g y) := by
  obtain ⟨a,k,u,v⟩ := h.approx
  refine limit ((hf.tendsto x).comp u) ((hg.tendsto y).comp v) (fun n => ?_)
  rw [Function.comp_apply, Function.comp_apply, ← left, ← right, ← flip_map]
  exact ((k n).map id (fun _ hp => hp) j hj).kin r s

variable [r.M.R.IsDense] [r.M.R.FormComplete] [s.M.R.IsDense] [s.M.R.FormComplete]

theorem Kin.iso (h : r.Kin s q G x y) (e : IsoA X Y) :
    r.Kin s q G (r.M.panIso e x) (s.M.panIso e y) :=
  h.map (r.M.continuous_panIso e) (s.M.continuous_panIso e)
    ((duo T).map e.hom) (fun _ => G.map _) (r.pan_iso e) (s.pan_iso e)

theorem Kin.cyl (h : r.Kin s q G x y) (Y : B.R.N) :
    r.Kin s q G (r.M.tenPan x (⊤ : r.Pan Y)) (s.M.tenPan y ⊤) :=
  h.map (r.M.tenPan_right X _).continuous (s.M.tenPan_right X _).continuous
    ((duo T).ten.cyl Y) (fun _ => G.cyl _) (fun m => r.pan_cyl m Y) (fun m => s.pan_cyl m Y)

theorem Kin.lcyl (h : r.Kin s q G x y) (Y : B.R.N) :
    r.Kin s q G (r.M.tenPan (⊤ : r.Pan Y) x) (s.M.tenPan ⊤ y) :=
  h.map (r.M.tenPan_left _ X).continuous (s.M.tenPan_left _ X).continuous
    ((duo T).ten.lcyl Y) (fun _ => G.lcyl _) (r.pan_lcyl Y) (s.pan_lcyl Y)

theorem Paired.iso (h : r.Paired s q G p x y) (e : IsoA X Y) :
    r.Paired s q G p (r.M.panIso e x) (s.M.panIso e y) :=
  ⟨h.kin.iso e, h.native, (h.fits.iso e).le, (h.symm.fits.iso e).le⟩

theorem Paired.cyl (h : r.Paired s q G p x y) (Y : B.R.N) :
    r.Paired s q G p (r.M.tenPan x (⊤ : r.Pan Y)) (s.M.tenPan y ⊤) :=
  ⟨h.kin.cyl Y, h.native, (h.fits.cyl Y).le, (h.symm.fits.cyl Y).le⟩

theorem Paired.lcyl (h : r.Paired s q G p x y) (Y : B.R.N) :
    r.Paired s q G p (r.M.tenPan (⊤ : r.Pan Y) x) (s.M.tenPan ⊤ y) :=
  ⟨h.kin.lcyl Y, h.native, (h.fits.lcyl Y).le, (h.symm.fits.lcyl Y).le⟩

theorem Paired.adjoin (h : r.Paired s q G p x y) {d : (duo T).pred X} (hd : G.mem d) :
    r.Paired s q G p (x.widen (r.M.cut d)) (y.widen (s.M.cut d)) := by
  rw [h.fits.widen_eq, h.symm.fits.widen_eq]
  exact (r.paired_red s h.native hd).sup h.kin

theorem Paired.cage (h : r.Paired s q G p x y) {d : (duo T).pred Y} (hd : G.mem d) :
    r.Paired s q G p (r.M.cagePan d x) (s.M.cagePan d y) := by
  rw [r.M.cagePan_widen h.fits.bound, s.M.cagePan_widen h.symm.fits.bound]
  exact (h.lcyl Y).adjoin (G.cyl X hd)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
