# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

from typing import Dict, TextIO, Optional
from metadata import RegressionMetadata
import json

def create_dvsim_report_dict(tool: str, block_name: str, block_variant: str,
        test_summary_dict: Dict[str, Dict[str, int]],
        cov_summary_dict: Optional[Dict[str, Optional[float]]]) -> Dict:
    '''Produces a dvsim json style dict for given test and coverage results'''

    dvsim_test_info = []

    for test_name, test_info in test_summary_dict.items():
        total_runs = test_info['passing'] + test_info['failing']

        dvsim_test_info.append({
            'name': test_name,
            'max_runtime_s': 0,
            'simulated_time_us': 0,
            'passing_runs': test_info['passing'],
            'total_runs': total_runs,
            'pass_rate': round((test_info['passing'] / total_runs) * 100, 2)
        })

    if cov_summary_dict:
        dvsim_cov_summary_dict = {
            name: value * 100 if value is not None else None
            for name, value in cov_summary_dict.items()
        }
    else:
        dvsim_cov_summary_dict = {}

    return {
        'tool': 'xcelium' if tool == 'xlm' else tool,
        'block_name': block_name,
        'block_variant': block_variant,
        'results' : {
            'coverage': dvsim_cov_summary_dict,
            'testpoints' : [],
            'unmapped_tests' : dvsim_test_info
            },
    }

def output_results_dvsim_json(md: RegressionMetadata,
        test_summary_dict: Dict[str, Dict[str, int]],
        cov_summary_dict: Optional[Dict[str, Optional[float]]],
        dest: TextIO):
    '''Write dvsim compatible JSON for given test and coverage results to
       dest.
    '''
    json_content = json.dumps(create_dvsim_report_dict(md.simulator, 'ibex',
        md.ibex_config, test_summary_dict, cov_summary_dict))

    dest.write(json_content)
