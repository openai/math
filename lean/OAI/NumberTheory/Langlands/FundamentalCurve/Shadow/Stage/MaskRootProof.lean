module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.MaskRoot
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Lab.MaskPlace
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ProjectorsBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench.Feather.BenchPacks
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench.BenchDetect
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.PacksRows.SeedWorks

/-! # Proof of root criterion -/


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {M : Type} {d : M → Model k P} {X : Type}

variable {B : Stage d}

private theorem row_light {b : X → M} {s : ∀ x, Scores A (d (b x)).R}
    (play : ∀ x, (s x).Play (d (b x))) {m i}
    (hm : B.Light b s m i) (r : B.Rows) :
    B.Light b s (m.map (B.rowMap r).toRingHom) (r i) := by
  let := play
  refine ⟨fun S => ?_, fun x S => ?_, fun x S => ?_⟩
  · have hmem := B.rowMap_mem (hm.mem S) r
    rw [Finset.map_singleton] at hmem
    exact hmem
  · exact ((s x).pres_move (B.rowMove r)).clear (hm.clear x S)
  · change (s x).rank (B.read _ (B.rowMap r _)) ≤ _
    rw [B.read_rowMap, ((s x).pres_move _).rank, mul_one]
    exact hm.rank x S

open Pairing

public theorem maskRootAPI : MaskRootAPI := by
  intro G A k W _ P M d B b s _ h hc hs hcoin hm
  obtain ⟨i,p,hp⟩ := exists_projectors (d b) s hcoin hm hc
  have lab : B.Lab (fun _ : Unit => b) (fun _ => s) := by
    refine ⟨fun _ => inferInstance, fun a ha => ?_, fun _ => h.rat⟩
    obtain ⟨I,hm⟩ := a.cover
    apply B.values_injective
    rw [map_zero]
    exact h.faithful (Obs.bg hm) (zero_mem _) (ha ())
  let t := lab.bench
  have af c (hn : ∀ x, 0 ≤ c x) : t.Affordable c := by
    refine ⟨hn, ?_⟩
    intro I a r _ ha hh hca
    have ca : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        s.rank (B.read b (a m) - B.read b (a n)) ≤ ε := by
      intro ε hε
      obtain ⟨N,hN⟩ := hca ε hε
      exact ⟨N, fun m hm n hn => by rw [← map_sub]; exact hN m hm n hn ()⟩
    obtain ⟨z,hz,hl⟩ := h.complete I (c () * r) a ha (fun n => hh n ()) ca
    exact ⟨z,hz,fun _ => by simp only [← map_sub] at hl; exact hl⟩
  intro g hcop
  obtain ⟨D,hd,hseed⟩ := t.seed
    (fun a u v => af _ (fun x => add_nonneg (add_nonneg (t.nonneg x a)
      (t.nonneg x u)) (t.nonneg x v))) g hcop
  choose f hf he using fun S => h.clear i _ (hp.mem S) (hp.clear S)
  have comm S T : Commute (f S) (f T) := by
    refine h.faithful (mul_mem (hf _) (hf _)) (mul_mem (hf _) (hf _)) ?_
    change f S b * f T b = f T b * f S b
    rw [he, he, ← hp.inf, ← hp.inf, inf_comm]
  have pf : Projectors (d b) s i (fun S => f S b) := by simpa only [he] using hp
  obtain ⟨j,hj,m,hlight⟩ := lab.place i f hf comm (fun _ => pf) D hd
  obtain ⟨C,hg,he,he'⟩ := hseed j hj m (lab.feather (fun _ => hs) hlight)
  subst m
  subst j
  refine ⟨C.clock, ClockSeed.PacksRows.works (C := C) ?_, hg⟩
  intro r I hi a w c ha hw hh
  exact (lab.feather (fun _ => hs) (row_light lab.play hlight r)).packs hi
    (af (fun _ => max 0 c) (fun _ => le_max_left ..)) a w ha hw
    (fun n _ => (hh n).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (zero_le_one.trans (hw n))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
