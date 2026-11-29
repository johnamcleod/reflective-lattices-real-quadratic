import ReflectZphi.Data.Cert3.C083.Base

namespace ReflectZphi.Data.Cert3.C083

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem subd7_7_256 : subd7_7 [0, 2, 1] = true := by decide +kernel
theorem subd7_7_257 : subd7_7 [0, 2, 2] = true := by decide +kernel
theorem subd7_7_258 : subd7_7 [0, 2, 3] = true := by decide +kernel
theorem subd7_7_259 : subd7_7 [0, 2, 4] = true := by decide +kernel
theorem subd7_7_260 : subd7_7 [0, 2, 5] = true := by decide +kernel
theorem subd7_7_261 : subd7_7 [0, 2, 6] = true := by decide +kernel
theorem subd7_7_262 : subd7_7 [0, 3] = true := by decide +kernel
theorem subd7_7_263 : subd7_7 [0, 4] = true := by decide +kernel
theorem subd7_7_264 : subd7_7 [0, 5] = true := by decide +kernel
theorem subd7_7_265 : subd7_7 [0, 6] = true := by decide +kernel
theorem subd7_7_266 : subd7_7 [1, -7] = true := by decide +kernel
theorem subd7_7_267 : subd7_7 [1, -6] = true := by decide +kernel
theorem subd7_7_268 : subd7_7 [1, -5] = true := by decide +kernel
theorem subd7_7_269 : subd7_7 [1, -4] = true := by decide +kernel
theorem subd7_7_270 : subd7_7 [1, -3] = true := by decide +kernel
theorem subd7_7_271 : subd7_7 [1, -2, -8] = true := by decide +kernel
theorem subd7_7_272 : subd7_7 [1, -2, -7] = true := by decide +kernel
theorem subd7_7_273 : subd7_7 [1, -2, -6] = true := by decide +kernel
theorem subd7_7_274 : subd7_7 [1, -2, -5] = true := by decide +kernel
theorem subd7_7_275 : subd7_7 [1, -2, -4] = true := by decide +kernel
theorem subd7_7_276 : subd7_7 [1, -2, -3] = true := by decide +kernel
theorem subd7_7_277 : subd7_7 [1, -2, -2] = true := by decide +kernel
theorem subd7_7_278 : subd7_7 [1, -2, -1] = true := by decide +kernel
theorem subd7_7_279 : subd7_7 [1, -2, 0] = true := by decide +kernel
theorem subd7_7_280 : subd7_7 [1, -2, 1] = true := by decide +kernel
theorem subd7_7_281 : subd7_7 [1, -2, 2] = true := by decide +kernel
theorem subd7_7_282 : subd7_7 [1, -2, 3] = true := by decide +kernel
theorem subd7_7_283 : subd7_7 [1, -2, 4] = true := by decide +kernel
theorem subd7_7_284 : subd7_7 [1, -2, 5] = true := by decide +kernel
theorem subd7_7_285 : subd7_7 [1, -2, 6] = true := by decide +kernel
theorem subd7_7_286 : subd7_7 [1, -2, 7] = true := by decide +kernel
theorem subd7_7_287 : subd7_7 [1, -2, 8] = true := by decide +kernel
theorem sbd7_7_8 : ∀ q ∈ blkd7_7_8, subd7_7 q = true := by
  unfold blkd7_7_8
  exact List.forall_mem_cons.2 ⟨subd7_7_256, List.forall_mem_cons.2 ⟨subd7_7_257, List.forall_mem_cons.2 ⟨subd7_7_258, List.forall_mem_cons.2 ⟨subd7_7_259, List.forall_mem_cons.2 ⟨subd7_7_260, List.forall_mem_cons.2 ⟨subd7_7_261, List.forall_mem_cons.2 ⟨subd7_7_262, List.forall_mem_cons.2 ⟨subd7_7_263, List.forall_mem_cons.2 ⟨subd7_7_264, List.forall_mem_cons.2 ⟨subd7_7_265, List.forall_mem_cons.2 ⟨subd7_7_266, List.forall_mem_cons.2 ⟨subd7_7_267, List.forall_mem_cons.2 ⟨subd7_7_268, List.forall_mem_cons.2 ⟨subd7_7_269, List.forall_mem_cons.2 ⟨subd7_7_270, List.forall_mem_cons.2 ⟨subd7_7_271, List.forall_mem_cons.2 ⟨subd7_7_272, List.forall_mem_cons.2 ⟨subd7_7_273, List.forall_mem_cons.2 ⟨subd7_7_274, List.forall_mem_cons.2 ⟨subd7_7_275, List.forall_mem_cons.2 ⟨subd7_7_276, List.forall_mem_cons.2 ⟨subd7_7_277, List.forall_mem_cons.2 ⟨subd7_7_278, List.forall_mem_cons.2 ⟨subd7_7_279, List.forall_mem_cons.2 ⟨subd7_7_280, List.forall_mem_cons.2 ⟨subd7_7_281, List.forall_mem_cons.2 ⟨subd7_7_282, List.forall_mem_cons.2 ⟨subd7_7_283, List.forall_mem_cons.2 ⟨subd7_7_284, List.forall_mem_cons.2 ⟨subd7_7_285, List.forall_mem_cons.2 ⟨subd7_7_286, List.forall_mem_cons.2 ⟨subd7_7_287, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_288 : subd7_7 [1, -1, -8] = true := by decide +kernel
theorem subd7_7_289 : subd7_7 [1, -1, -7] = true := by decide +kernel
theorem subd7_7_290 : subd7_7 [1, -1, -6] = true := by decide +kernel
theorem subd7_7_291 : subd7_7 [1, -1, -5] = true := by decide +kernel
theorem subd7_7_292 : subd7_7 [1, -1, -4] = true := by decide +kernel
theorem subd7_7_293 : subd7_7 [1, -1, -3] = true := by decide +kernel
theorem subd7_7_294 : subd7_7 [1, -1, -2] = true := by decide +kernel
theorem subd7_7_295 : subd7_7 [1, -1, -1] = true := by decide +kernel
theorem subd7_7_296 : subd7_7 [1, -1, 0] = true := by decide +kernel
theorem subd7_7_297 : subd7_7 [1, -1, 1] = true := by decide +kernel
theorem subd7_7_298 : subd7_7 [1, -1, 2] = true := by decide +kernel
theorem subd7_7_299 : subd7_7 [1, -1, 3] = true := by decide +kernel
theorem subd7_7_300 : subd7_7 [1, -1, 4] = true := by decide +kernel
theorem subd7_7_301 : subd7_7 [1, -1, 5] = true := by decide +kernel
theorem subd7_7_302 : subd7_7 [1, -1, 6] = true := by decide +kernel
theorem subd7_7_303 : subd7_7 [1, -1, 7] = true := by decide +kernel
theorem subd7_7_304 : subd7_7 [1, -1, 8] = true := by decide +kernel
theorem subd7_7_305 : subd7_7 [1, 0, -9] = true := by decide +kernel
theorem subd7_7_306 : subd7_7 [1, 0, -8] = true := by decide +kernel
theorem subd7_7_307 : subd7_7 [1, 0, -7] = true := by decide +kernel
theorem subd7_7_308 : subd7_7 [1, 0, -6] = true := by decide +kernel
theorem subd7_7_309 : subd7_7 [1, 0, -5] = true := by decide +kernel
theorem subd7_7_310 : subd7_7 [1, 0, -4] = true := by decide +kernel
theorem subd7_7_311 : subd7_7 [1, 0, -3] = true := by decide +kernel
theorem subd7_7_312 : subd7_7 [1, 0, -2] = true := by decide +kernel
theorem subd7_7_313 : subd7_7 [1, 0, -1] = true := by decide +kernel
theorem subd7_7_314 : subd7_7 [1, 0, 0] = true := by decide +kernel
theorem subd7_7_315 : subd7_7 [1, 0, 1] = true := by decide +kernel
theorem subd7_7_316 : subd7_7 [1, 0, 2] = true := by decide +kernel
theorem subd7_7_317 : subd7_7 [1, 0, 3] = true := by decide +kernel
theorem subd7_7_318 : subd7_7 [1, 0, 4] = true := by decide +kernel
theorem subd7_7_319 : subd7_7 [1, 0, 5] = true := by decide +kernel
theorem sbd7_7_9 : ∀ q ∈ blkd7_7_9, subd7_7 q = true := by
  unfold blkd7_7_9
  exact List.forall_mem_cons.2 ⟨subd7_7_288, List.forall_mem_cons.2 ⟨subd7_7_289, List.forall_mem_cons.2 ⟨subd7_7_290, List.forall_mem_cons.2 ⟨subd7_7_291, List.forall_mem_cons.2 ⟨subd7_7_292, List.forall_mem_cons.2 ⟨subd7_7_293, List.forall_mem_cons.2 ⟨subd7_7_294, List.forall_mem_cons.2 ⟨subd7_7_295, List.forall_mem_cons.2 ⟨subd7_7_296, List.forall_mem_cons.2 ⟨subd7_7_297, List.forall_mem_cons.2 ⟨subd7_7_298, List.forall_mem_cons.2 ⟨subd7_7_299, List.forall_mem_cons.2 ⟨subd7_7_300, List.forall_mem_cons.2 ⟨subd7_7_301, List.forall_mem_cons.2 ⟨subd7_7_302, List.forall_mem_cons.2 ⟨subd7_7_303, List.forall_mem_cons.2 ⟨subd7_7_304, List.forall_mem_cons.2 ⟨subd7_7_305, List.forall_mem_cons.2 ⟨subd7_7_306, List.forall_mem_cons.2 ⟨subd7_7_307, List.forall_mem_cons.2 ⟨subd7_7_308, List.forall_mem_cons.2 ⟨subd7_7_309, List.forall_mem_cons.2 ⟨subd7_7_310, List.forall_mem_cons.2 ⟨subd7_7_311, List.forall_mem_cons.2 ⟨subd7_7_312, List.forall_mem_cons.2 ⟨subd7_7_313, List.forall_mem_cons.2 ⟨subd7_7_314, List.forall_mem_cons.2 ⟨subd7_7_315, List.forall_mem_cons.2 ⟨subd7_7_316, List.forall_mem_cons.2 ⟨subd7_7_317, List.forall_mem_cons.2 ⟨subd7_7_318, List.forall_mem_cons.2 ⟨subd7_7_319, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_320 : subd7_7 [1, 0, 6] = true := by decide +kernel
theorem subd7_7_321 : subd7_7 [1, 0, 7] = true := by decide +kernel
theorem subd7_7_322 : subd7_7 [1, 1, -9] = true := by decide +kernel
theorem subd7_7_323 : subd7_7 [1, 1, -8] = true := by decide +kernel
theorem subd7_7_324 : subd7_7 [1, 1, -7] = true := by decide +kernel
theorem subd7_7_325 : subd7_7 [1, 1, -6] = true := by decide +kernel
theorem subd7_7_326 : subd7_7 [1, 1, -5] = true := by decide +kernel
theorem subd7_7_327 : subd7_7 [1, 1, -4] = true := by decide +kernel
theorem subd7_7_328 : subd7_7 [1, 1, -3] = true := by decide +kernel
theorem subd7_7_329 : subd7_7 [1, 1, -2] = true := by decide +kernel
theorem subd7_7_330 : subd7_7 [1, 1, -1] = true := by decide +kernel
theorem subd7_7_331 : subd7_7 [1, 1, 0] = true := by decide +kernel
theorem subd7_7_332 : subd7_7 [1, 1, 1] = true := by decide +kernel
theorem subd7_7_333 : subd7_7 [1, 1, 2] = true := by decide +kernel
theorem subd7_7_334 : subd7_7 [1, 1, 3] = true := by decide +kernel
theorem subd7_7_335 : subd7_7 [1, 1, 4] = true := by decide +kernel
theorem subd7_7_336 : subd7_7 [1, 1, 5] = true := by decide +kernel
theorem subd7_7_337 : subd7_7 [1, 1, 6] = true := by decide +kernel
theorem subd7_7_338 : subd7_7 [1, 1, 7] = true := by decide +kernel
theorem subd7_7_339 : subd7_7 [1, 2, -9] = true := by decide +kernel
theorem subd7_7_340 : subd7_7 [1, 2, -8] = true := by decide +kernel
theorem subd7_7_341 : subd7_7 [1, 2, -7] = true := by decide +kernel
theorem subd7_7_342 : subd7_7 [1, 2, -6] = true := by decide +kernel
theorem subd7_7_343 : subd7_7 [1, 2, -5] = true := by decide +kernel
theorem subd7_7_344 : subd7_7 [1, 2, -4] = true := by decide +kernel
theorem subd7_7_345 : subd7_7 [1, 2, -3] = true := by decide +kernel
theorem subd7_7_346 : subd7_7 [1, 2, -2] = true := by decide +kernel
theorem subd7_7_347 : subd7_7 [1, 2, -1] = true := by decide +kernel
theorem subd7_7_348 : subd7_7 [1, 2, 0] = true := by decide +kernel
theorem subd7_7_349 : subd7_7 [1, 2, 1] = true := by decide +kernel
theorem subd7_7_350 : subd7_7 [1, 2, 2] = true := by decide +kernel
theorem subd7_7_351 : subd7_7 [1, 2, 3] = true := by decide +kernel
theorem sbd7_7_10 : ∀ q ∈ blkd7_7_10, subd7_7 q = true := by
  unfold blkd7_7_10
  exact List.forall_mem_cons.2 ⟨subd7_7_320, List.forall_mem_cons.2 ⟨subd7_7_321, List.forall_mem_cons.2 ⟨subd7_7_322, List.forall_mem_cons.2 ⟨subd7_7_323, List.forall_mem_cons.2 ⟨subd7_7_324, List.forall_mem_cons.2 ⟨subd7_7_325, List.forall_mem_cons.2 ⟨subd7_7_326, List.forall_mem_cons.2 ⟨subd7_7_327, List.forall_mem_cons.2 ⟨subd7_7_328, List.forall_mem_cons.2 ⟨subd7_7_329, List.forall_mem_cons.2 ⟨subd7_7_330, List.forall_mem_cons.2 ⟨subd7_7_331, List.forall_mem_cons.2 ⟨subd7_7_332, List.forall_mem_cons.2 ⟨subd7_7_333, List.forall_mem_cons.2 ⟨subd7_7_334, List.forall_mem_cons.2 ⟨subd7_7_335, List.forall_mem_cons.2 ⟨subd7_7_336, List.forall_mem_cons.2 ⟨subd7_7_337, List.forall_mem_cons.2 ⟨subd7_7_338, List.forall_mem_cons.2 ⟨subd7_7_339, List.forall_mem_cons.2 ⟨subd7_7_340, List.forall_mem_cons.2 ⟨subd7_7_341, List.forall_mem_cons.2 ⟨subd7_7_342, List.forall_mem_cons.2 ⟨subd7_7_343, List.forall_mem_cons.2 ⟨subd7_7_344, List.forall_mem_cons.2 ⟨subd7_7_345, List.forall_mem_cons.2 ⟨subd7_7_346, List.forall_mem_cons.2 ⟨subd7_7_347, List.forall_mem_cons.2 ⟨subd7_7_348, List.forall_mem_cons.2 ⟨subd7_7_349, List.forall_mem_cons.2 ⟨subd7_7_350, List.forall_mem_cons.2 ⟨subd7_7_351, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_352 : subd7_7 [1, 2, 4] = true := by decide +kernel
theorem subd7_7_353 : subd7_7 [1, 2, 5] = true := by decide +kernel
theorem subd7_7_354 : subd7_7 [1, 2, 6] = true := by decide +kernel
theorem subd7_7_355 : subd7_7 [1, 3] = true := by decide +kernel
theorem subd7_7_356 : subd7_7 [1, 4] = true := by decide +kernel
theorem subd7_7_357 : subd7_7 [1, 5] = true := by decide +kernel
theorem subd7_7_358 : subd7_7 [1, 6] = true := by decide +kernel
theorem subd7_7_359 : subd7_7 [2, -6] = true := by decide +kernel
theorem subd7_7_360 : subd7_7 [2, -5] = true := by decide +kernel
theorem subd7_7_361 : subd7_7 [2, -4] = true := by decide +kernel
theorem subd7_7_362 : subd7_7 [2, -3] = true := by decide +kernel
theorem subd7_7_363 : subd7_7 [2, -2] = true := by decide +kernel
theorem subd7_7_364 : subd7_7 [2, -1, -8] = true := by decide +kernel
theorem subd7_7_365 : subd7_7 [2, -1, -7] = true := by decide +kernel
theorem subd7_7_366 : subd7_7 [2, -1, -6] = true := by decide +kernel
theorem subd7_7_367 : subd7_7 [2, -1, -5] = true := by decide +kernel
theorem subd7_7_368 : subd7_7 [2, -1, -4] = true := by decide +kernel
theorem subd7_7_369 : subd7_7 [2, -1, -3] = true := by decide +kernel
theorem subd7_7_370 : subd7_7 [2, -1, -2] = true := by decide +kernel
theorem subd7_7_371 : subd7_7 [2, -1, -1] = true := by decide +kernel
theorem subd7_7_372 : subd7_7 [2, -1, 0] = true := by decide +kernel
theorem subd7_7_373 : subd7_7 [2, -1, 1] = true := by decide +kernel
theorem subd7_7_374 : subd7_7 [2, -1, 2] = true := by decide +kernel
theorem subd7_7_375 : subd7_7 [2, -1, 3] = true := by decide +kernel
theorem subd7_7_376 : subd7_7 [2, -1, 4] = true := by decide +kernel
theorem subd7_7_377 : subd7_7 [2, -1, 5] = true := by decide +kernel
theorem subd7_7_378 : subd7_7 [2, -1, 6] = true := by decide +kernel
theorem subd7_7_379 : subd7_7 [2, -1, 7] = true := by decide +kernel
theorem subd7_7_380 : subd7_7 [2, 0, -9] = true := by decide +kernel
theorem subd7_7_381 : subd7_7 [2, 0, -8] = true := by decide +kernel
theorem subd7_7_382 : subd7_7 [2, 0, -7] = true := by decide +kernel
theorem subd7_7_383 : subd7_7 [2, 0, -6] = true := by decide +kernel
theorem sbd7_7_11 : ∀ q ∈ blkd7_7_11, subd7_7 q = true := by
  unfold blkd7_7_11
  exact List.forall_mem_cons.2 ⟨subd7_7_352, List.forall_mem_cons.2 ⟨subd7_7_353, List.forall_mem_cons.2 ⟨subd7_7_354, List.forall_mem_cons.2 ⟨subd7_7_355, List.forall_mem_cons.2 ⟨subd7_7_356, List.forall_mem_cons.2 ⟨subd7_7_357, List.forall_mem_cons.2 ⟨subd7_7_358, List.forall_mem_cons.2 ⟨subd7_7_359, List.forall_mem_cons.2 ⟨subd7_7_360, List.forall_mem_cons.2 ⟨subd7_7_361, List.forall_mem_cons.2 ⟨subd7_7_362, List.forall_mem_cons.2 ⟨subd7_7_363, List.forall_mem_cons.2 ⟨subd7_7_364, List.forall_mem_cons.2 ⟨subd7_7_365, List.forall_mem_cons.2 ⟨subd7_7_366, List.forall_mem_cons.2 ⟨subd7_7_367, List.forall_mem_cons.2 ⟨subd7_7_368, List.forall_mem_cons.2 ⟨subd7_7_369, List.forall_mem_cons.2 ⟨subd7_7_370, List.forall_mem_cons.2 ⟨subd7_7_371, List.forall_mem_cons.2 ⟨subd7_7_372, List.forall_mem_cons.2 ⟨subd7_7_373, List.forall_mem_cons.2 ⟨subd7_7_374, List.forall_mem_cons.2 ⟨subd7_7_375, List.forall_mem_cons.2 ⟨subd7_7_376, List.forall_mem_cons.2 ⟨subd7_7_377, List.forall_mem_cons.2 ⟨subd7_7_378, List.forall_mem_cons.2 ⟨subd7_7_379, List.forall_mem_cons.2 ⟨subd7_7_380, List.forall_mem_cons.2 ⟨subd7_7_381, List.forall_mem_cons.2 ⟨subd7_7_382, List.forall_mem_cons.2 ⟨subd7_7_383, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_384 : subd7_7 [2, 0, -5] = true := by decide +kernel
theorem subd7_7_385 : subd7_7 [2, 0, -4] = true := by decide +kernel
theorem subd7_7_386 : subd7_7 [2, 0, -3] = true := by decide +kernel
theorem subd7_7_387 : subd7_7 [2, 0, -2] = true := by decide +kernel
theorem subd7_7_388 : subd7_7 [2, 0, -1] = true := by decide +kernel
theorem subd7_7_389 : subd7_7 [2, 0, 0] = true := by decide +kernel
theorem subd7_7_390 : subd7_7 [2, 0, 1] = true := by decide +kernel
theorem subd7_7_391 : subd7_7 [2, 0, 2] = true := by decide +kernel
theorem subd7_7_392 : subd7_7 [2, 0, 3] = true := by decide +kernel
theorem subd7_7_393 : subd7_7 [2, 0, 4] = true := by decide +kernel
theorem subd7_7_394 : subd7_7 [2, 0, 5] = true := by decide +kernel
theorem subd7_7_395 : subd7_7 [2, 0, 6] = true := by decide +kernel
theorem subd7_7_396 : subd7_7 [2, 1, -9] = true := by decide +kernel
theorem subd7_7_397 : subd7_7 [2, 1, -8] = true := by decide +kernel
theorem subd7_7_398 : subd7_7 [2, 1, -7] = true := by decide +kernel
theorem subd7_7_399 : subd7_7 [2, 1, -6] = true := by decide +kernel
theorem subd7_7_400 : subd7_7 [2, 1, -5] = true := by decide +kernel
theorem subd7_7_401 : subd7_7 [2, 1, -4] = true := by decide +kernel
theorem subd7_7_402 : subd7_7 [2, 1, -3] = true := by decide +kernel
theorem subd7_7_403 : subd7_7 [2, 1, -2] = true := by decide +kernel
theorem subd7_7_404 : subd7_7 [2, 1, -1] = true := by decide +kernel
theorem subd7_7_405 : subd7_7 [2, 1, 0] = true := by decide +kernel
theorem subd7_7_406 : subd7_7 [2, 1, 1] = true := by decide +kernel
theorem subd7_7_407 : subd7_7 [2, 1, 2] = true := by decide +kernel
theorem subd7_7_408 : subd7_7 [2, 1, 3] = true := by decide +kernel
theorem subd7_7_409 : subd7_7 [2, 1, 4] = true := by decide +kernel
theorem subd7_7_410 : subd7_7 [2, 1, 5] = true := by decide +kernel
theorem subd7_7_411 : subd7_7 [2, 1, 6] = true := by decide +kernel
theorem subd7_7_412 : subd7_7 [2, 2] = true := by decide +kernel
theorem subd7_7_413 : subd7_7 [2, 3] = true := by decide +kernel
theorem subd7_7_414 : subd7_7 [2, 4] = true := by decide +kernel
theorem subd7_7_415 : subd7_7 [2, 5] = true := by decide +kernel
theorem sbd7_7_12 : ∀ q ∈ blkd7_7_12, subd7_7 q = true := by
  unfold blkd7_7_12
  exact List.forall_mem_cons.2 ⟨subd7_7_384, List.forall_mem_cons.2 ⟨subd7_7_385, List.forall_mem_cons.2 ⟨subd7_7_386, List.forall_mem_cons.2 ⟨subd7_7_387, List.forall_mem_cons.2 ⟨subd7_7_388, List.forall_mem_cons.2 ⟨subd7_7_389, List.forall_mem_cons.2 ⟨subd7_7_390, List.forall_mem_cons.2 ⟨subd7_7_391, List.forall_mem_cons.2 ⟨subd7_7_392, List.forall_mem_cons.2 ⟨subd7_7_393, List.forall_mem_cons.2 ⟨subd7_7_394, List.forall_mem_cons.2 ⟨subd7_7_395, List.forall_mem_cons.2 ⟨subd7_7_396, List.forall_mem_cons.2 ⟨subd7_7_397, List.forall_mem_cons.2 ⟨subd7_7_398, List.forall_mem_cons.2 ⟨subd7_7_399, List.forall_mem_cons.2 ⟨subd7_7_400, List.forall_mem_cons.2 ⟨subd7_7_401, List.forall_mem_cons.2 ⟨subd7_7_402, List.forall_mem_cons.2 ⟨subd7_7_403, List.forall_mem_cons.2 ⟨subd7_7_404, List.forall_mem_cons.2 ⟨subd7_7_405, List.forall_mem_cons.2 ⟨subd7_7_406, List.forall_mem_cons.2 ⟨subd7_7_407, List.forall_mem_cons.2 ⟨subd7_7_408, List.forall_mem_cons.2 ⟨subd7_7_409, List.forall_mem_cons.2 ⟨subd7_7_410, List.forall_mem_cons.2 ⟨subd7_7_411, List.forall_mem_cons.2 ⟨subd7_7_412, List.forall_mem_cons.2 ⟨subd7_7_413, List.forall_mem_cons.2 ⟨subd7_7_414, List.forall_mem_cons.2 ⟨subd7_7_415, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_416 : subd7_7 [3, -6] = true := by decide +kernel
theorem subd7_7_417 : subd7_7 [3, -5] = true := by decide +kernel
theorem subd7_7_418 : subd7_7 [3, -4] = true := by decide +kernel
theorem subd7_7_419 : subd7_7 [3, -3] = true := by decide +kernel
theorem subd7_7_420 : subd7_7 [3, -2] = true := by decide +kernel
theorem subd7_7_421 : subd7_7 [3, -1] = true := by decide +kernel
theorem subd7_7_422 : subd7_7 [3, 0] = true := by decide +kernel
theorem subd7_7_423 : subd7_7 [3, 1] = true := by decide +kernel
theorem subd7_7_424 : subd7_7 [3, 2] = true := by decide +kernel
theorem subd7_7_425 : subd7_7 [3, 3] = true := by decide +kernel
theorem subd7_7_426 : subd7_7 [3, 4] = true := by decide +kernel
theorem subd7_7_427 : subd7_7 [3, 5] = true := by decide +kernel
theorem subd7_7_428 : subd7_7 [4, -5] = true := by decide +kernel
theorem subd7_7_429 : subd7_7 [4, -4] = true := by decide +kernel
theorem subd7_7_430 : subd7_7 [4, -3] = true := by decide +kernel
theorem subd7_7_431 : subd7_7 [4, -2] = true := by decide +kernel
theorem subd7_7_432 : subd7_7 [4, -1] = true := by decide +kernel
theorem subd7_7_433 : subd7_7 [4, 0] = true := by decide +kernel
theorem subd7_7_434 : subd7_7 [4, 1] = true := by decide +kernel
theorem subd7_7_435 : subd7_7 [4, 2] = true := by decide +kernel
theorem subd7_7_436 : subd7_7 [4, 3] = true := by decide +kernel
theorem subd7_7_437 : subd7_7 [4, 4] = true := by decide +kernel
theorem subd7_7_438 : subd7_7 [5] = true := by decide +kernel
theorem sbd7_7_13 : ∀ q ∈ blkd7_7_13, subd7_7 q = true := by
  unfold blkd7_7_13
  exact List.forall_mem_cons.2 ⟨subd7_7_416, List.forall_mem_cons.2 ⟨subd7_7_417, List.forall_mem_cons.2 ⟨subd7_7_418, List.forall_mem_cons.2 ⟨subd7_7_419, List.forall_mem_cons.2 ⟨subd7_7_420, List.forall_mem_cons.2 ⟨subd7_7_421, List.forall_mem_cons.2 ⟨subd7_7_422, List.forall_mem_cons.2 ⟨subd7_7_423, List.forall_mem_cons.2 ⟨subd7_7_424, List.forall_mem_cons.2 ⟨subd7_7_425, List.forall_mem_cons.2 ⟨subd7_7_426, List.forall_mem_cons.2 ⟨subd7_7_427, List.forall_mem_cons.2 ⟨subd7_7_428, List.forall_mem_cons.2 ⟨subd7_7_429, List.forall_mem_cons.2 ⟨subd7_7_430, List.forall_mem_cons.2 ⟨subd7_7_431, List.forall_mem_cons.2 ⟨subd7_7_432, List.forall_mem_cons.2 ⟨subd7_7_433, List.forall_mem_cons.2 ⟨subd7_7_434, List.forall_mem_cons.2 ⟨subd7_7_435, List.forall_mem_cons.2 ⟨subd7_7_436, List.forall_mem_cons.2 ⟨subd7_7_437, List.forall_mem_cons.2 ⟨subd7_7_438, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_8 : ldCheck G d7_8.U d7_8.ms ldd7_8 = true := by decide +kernel
theorem pre_okd7_8 : subPre G cell7 d7_8 = true := by decide +kernel
theorem subd7_8_0 : subd7_8 [-2, -2] = true := by decide +kernel
theorem subd7_8_1 : subd7_8 [-2, -1] = true := by decide +kernel
theorem subd7_8_2 : subd7_8 [-2, 0] = true := by decide +kernel
theorem subd7_8_3 : subd7_8 [-2, 1] = true := by decide +kernel
theorem subd7_8_4 : subd7_8 [-2, 2] = true := by decide +kernel
theorem subd7_8_5 : subd7_8 [-1, -3] = true := by decide +kernel
theorem subd7_8_6 : subd7_8 [-1, -2] = true := by decide +kernel
theorem subd7_8_7 : subd7_8 [-1, -1] = true := by decide +kernel
theorem subd7_8_8 : subd7_8 [-1, 0] = true := by decide +kernel
theorem subd7_8_9 : subd7_8 [-1, 1] = true := by decide +kernel
theorem subd7_8_10 : subd7_8 [-1, 2] = true := by decide +kernel
theorem subd7_8_11 : subd7_8 [-1, 3] = true := by decide +kernel
theorem subd7_8_12 : subd7_8 [0, -4] = true := by decide +kernel
theorem subd7_8_13 : subd7_8 [0, -3] = true := by decide +kernel
theorem subd7_8_14 : subd7_8 [0, -2] = true := by decide +kernel
theorem subd7_8_15 : subd7_8 [0, -1] = true := by decide +kernel
theorem subd7_8_16 : subd7_8 [0, 0] = true := by decide +kernel
theorem subd7_8_17 : subd7_8 [0, 1] = true := by decide +kernel
theorem subd7_8_18 : subd7_8 [0, 2] = true := by decide +kernel
theorem subd7_8_19 : subd7_8 [0, 3] = true := by decide +kernel
theorem subd7_8_20 : subd7_8 [1, -4] = true := by decide +kernel
theorem subd7_8_21 : subd7_8 [1, -3] = true := by decide +kernel
theorem subd7_8_22 : subd7_8 [1, -2] = true := by decide +kernel
theorem subd7_8_23 : subd7_8 [1, -1] = true := by decide +kernel
theorem subd7_8_24 : subd7_8 [1, 0] = true := by decide +kernel
theorem subd7_8_25 : subd7_8 [1, 1] = true := by decide +kernel
theorem subd7_8_26 : subd7_8 [1, 2] = true := by decide +kernel
theorem subd7_8_27 : subd7_8 [2, -3] = true := by decide +kernel
theorem subd7_8_28 : subd7_8 [2, -2] = true := by decide +kernel
theorem subd7_8_29 : subd7_8 [2, -1] = true := by decide +kernel
theorem subd7_8_30 : subd7_8 [2, 0] = true := by decide +kernel
theorem subd7_8_31 : subd7_8 [2, 1] = true := by decide +kernel
theorem sbd7_8_0 : ∀ q ∈ blkd7_8_0, subd7_8 q = true := by
  unfold blkd7_8_0
  exact List.forall_mem_cons.2 ⟨subd7_8_0, List.forall_mem_cons.2 ⟨subd7_8_1, List.forall_mem_cons.2 ⟨subd7_8_2, List.forall_mem_cons.2 ⟨subd7_8_3, List.forall_mem_cons.2 ⟨subd7_8_4, List.forall_mem_cons.2 ⟨subd7_8_5, List.forall_mem_cons.2 ⟨subd7_8_6, List.forall_mem_cons.2 ⟨subd7_8_7, List.forall_mem_cons.2 ⟨subd7_8_8, List.forall_mem_cons.2 ⟨subd7_8_9, List.forall_mem_cons.2 ⟨subd7_8_10, List.forall_mem_cons.2 ⟨subd7_8_11, List.forall_mem_cons.2 ⟨subd7_8_12, List.forall_mem_cons.2 ⟨subd7_8_13, List.forall_mem_cons.2 ⟨subd7_8_14, List.forall_mem_cons.2 ⟨subd7_8_15, List.forall_mem_cons.2 ⟨subd7_8_16, List.forall_mem_cons.2 ⟨subd7_8_17, List.forall_mem_cons.2 ⟨subd7_8_18, List.forall_mem_cons.2 ⟨subd7_8_19, List.forall_mem_cons.2 ⟨subd7_8_20, List.forall_mem_cons.2 ⟨subd7_8_21, List.forall_mem_cons.2 ⟨subd7_8_22, List.forall_mem_cons.2 ⟨subd7_8_23, List.forall_mem_cons.2 ⟨subd7_8_24, List.forall_mem_cons.2 ⟨subd7_8_25, List.forall_mem_cons.2 ⟨subd7_8_26, List.forall_mem_cons.2 ⟨subd7_8_27, List.forall_mem_cons.2 ⟨subd7_8_28, List.forall_mem_cons.2 ⟨subd7_8_29, List.forall_mem_cons.2 ⟨subd7_8_30, List.forall_mem_cons.2 ⟨subd7_8_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C083
