module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.PortholeRealization
import OAI.NumberTheory.Langlands.PackOn.AmpResponse
import OAI.NumberTheory.Langlands.WireSys.Amplifier.Wheel
import OAI.NumberTheory.Langlands.WireSys.Preamp
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Split and rich stock by amplification -/

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {S : Store} (w : Stock N S)

private theorem of_row (u : w.port.W = 1) (d : w.F.SubquotDense)
    (sizes : ∀ r : ℝ, 0 ≤ r → ∃ X, len _ (w.F X) = r)
    (row : ∀ {Z X} (i : Mor Z (w.F X)) (Y),
      i.Monic → len _ Z = len _ (w.F Y) →
        ∃ p : w.arr X Y, (i ≫ₐ p).IsIso) :
    w.Sound := by
  have split {Z Z' X} (i : Mor Z (w.F X)) (f : Mor Z Z')
      (hi : i.Monic) (hf : f.Epic) : f.SplitEpi := by
    let k := f.ker.incl
    obtain ⟨Y, hy⟩ := sizes _ ((len _).nonneg f.ker.obj)
    obtain ⟨p, r, hr, _⟩ := row (k ≫ₐ i) Y (f.ker.incl_monic.seq hi) hy.symm
    have hr' : k ≫ₐ i ≫ₐ p ≫ₐ r = aid _ := by simpa only [Mor.seq_assoc] using hr
    let g := aid _ - (i ≫ₐ p ≫ₐ r) ≫ₐ k
    have hg : k ≫ₐ g = 0 := by
      unfold g
      rw [Mor.seq_sub, ← Mor.seq_assoc, hr', Mor.aid_seq, Mor.seq_aid, sub_self]
    refine ⟨f.exact_ker.desc hf g hg, ?_⟩
    apply hf.cancel.mp
    rw [← Mor.seq_assoc, ExactA.seq_desc]
    unfold g k
    rw [Mor.sub_seq, Mor.seq_assoc, Mor.ker_incl_seq, Mor.seq_zero, sub_zero,
      Mor.aid_seq, Mor.seq_aid]
  have emb (Z) : ∃ X, ∃ i : Mor Z (w.F X), i.Monic := by
    obtain ⟨X, _, i, f, hi, hf⟩ := d Z
    obtain ⟨r, hr⟩ := split i f hi hf
    have e : (r ≫ₐ f).Monic := hr.symm ▸ (IsoA.refl _).hom_monic
    exact ⟨X, _, e.of_seq.seq hi⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨X, hx⟩ := sizes r hr
    rw [w.port.len_val, u, one_mul] at hx
    exact ⟨X, hx⟩
  · intro Z Z' e
    obtain ⟨Y, hy⟩ := sizes _ ((len _).nonneg Z)
    obtain ⟨_, i, h⟩ := emb Z
    obtain ⟨_, j, k⟩ := emb Z'
    obtain ⟨_, a⟩ := row i Y h hy.symm
    obtain ⟨_, b⟩ := row j Y k (hy.trans e).symm
    exact ⟨a.iso.trans b.iso.symm⟩
  · intro Z Z' f h
    obtain ⟨_, i, k⟩ := emb Z
    exact split i f k h

variable {B : ChartBook S} {K : PackOn B N}

private theorem sound_port {C : Ac.{0}} [Abel C] [Measured C] {F : AF N C} {p : Porthole F}
    [p.sys.HasTransverse] (A : p.sys.Amplifier K w.sys)
    (full : A.Full) (c : K.Cofinal p.sys.mass)
    (u : w.port.W = 1) (d : w.F.SubquotDense) :
    w.Sound := by
  have sz (X) : len _ (w.F X) = p.sys.mass X := by
    rw [w.port.len_val, u, one_mul, A.base.mass_eq]
    exact (w.port.mass_eq _).symm
  have len_close {X : N} i x :
      (len _).sb (A.close (X := X) i x) = rk x := by
    have h := A.rk_close (X := X) i x
    change (len _).sb _ / w.port.W = _ at h
    rwa [u, div_one] at h
  apply of_row w u d
  · intro r hr
    obtain ⟨X, hx⟩ := p.sys.exists_mass r hr
    exact ⟨X, (sz X).trans hx⟩
  intro Z X f Y hf hy
  obtain ⟨i, x, hx⟩ := full f.range
  have rx : rk x = len _ Z := by rw [← len_close i x, hx]; exact (len _).rk_monic hf
  obtain ⟨W, g, hw, hg⟩ := p.sys.transverse (K.bat i ⊗ₒ X) (K.bat i ⊗ₒ Y)
  obtain ⟨j, k, h, _, ⟨e⟩⟩ := K.exists_split_covers _ c hw i
  let l := A.tick k (K.respond h e g)
  have eq : (len _).rk (f ≫ₐ l) = len _ Z := by
    change (len _).sb (f ≫ₐ A.tick k _).range = _
    rw [Mor.range_seq, ← hx, ← A.close_install h x, A.tick_push, len_close,
      K.respond_rank h e p.sys A.small hw, hg, rx, hy, sz, p.sys.mass_tensor,
      A.small, one_mul, min_self]
  exact ⟨l, (len_faithful _).isIso_iff.mpr ⟨eq, eq.trans hy⟩⟩

public theorem sound_amp [HasRealizations.{0}] {P : WireSys N} [P.HasTransverse]
    (A : P.Amplifier K w.sys) (full : A.Full) (c : K.Cofinal P.mass)
    (u : w.port.W = 1) (d : w.F.SubquotDense) :
    w.Sound := by
  obtain ⟨C, _, _, F, p, e, -, -, he, -⟩ := P.exists_porthole
  have := (e.inv he).hasTransverse
  exact sound_port w (A.pre (e.inv he)) (full.pre (fun x => e.inv_surjective he x))
    (fun X h => c X ((e.mass_eq X).trans h)) u d

end OAI.NumberTheory.Langlands.Stock
